import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows15360_15392 : List CellEndpoint := [
  ⟨3388512,3686389⟩,
  ⟨3388475,3686356⟩,
  ⟨3388438,3686322⟩,
  ⟨3388400,3686289⟩,
  ⟨3388363,3686256⟩,
  ⟨3388325,3686223⟩,
  ⟨3388288,3686190⟩,
  ⟨3388251,3686157⟩,
  ⟨3388213,3686124⟩,
  ⟨3388176,3686090⟩,
  ⟨3388139,3686057⟩,
  ⟨3388101,3686024⟩,
  ⟨3388064,3685991⟩,
  ⟨3388027,3685958⟩,
  ⟨3387989,3685925⟩,
  ⟨3387952,3685892⟩,
  ⟨3387915,3685858⟩,
  ⟨3387877,3685825⟩,
  ⟨3387840,3685792⟩,
  ⟨3387803,3685759⟩,
  ⟨3387765,3685726⟩,
  ⟨3387728,3685693⟩,
  ⟨3387691,3685660⟩,
  ⟨3387653,3685627⟩,
  ⟨3387616,3685594⟩,
  ⟨3387579,3685560⟩,
  ⟨3387541,3685527⟩,
  ⟨3387504,3685494⟩,
  ⟨3387467,3685461⟩,
  ⟨3387429,3685428⟩,
  ⟨3387392,3685395⟩,
  ⟨3387355,3685362⟩
]

theorem screenA353500Block15360_15392 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15360 screenA353500Boundary15392 screenA353500Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15360 screenA353500Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15392_15424 : List CellEndpoint := [
  ⟨3387317,3685329⟩,
  ⟨3387280,3685296⟩,
  ⟨3387243,3685263⟩,
  ⟨3387205,3685230⟩,
  ⟨3387168,3685196⟩,
  ⟨3387131,3685163⟩,
  ⟨3387094,3685130⟩,
  ⟨3387056,3685097⟩,
  ⟨3387019,3685064⟩,
  ⟨3386982,3685031⟩,
  ⟨3386944,3684998⟩,
  ⟨3386907,3684965⟩,
  ⟨3386870,3684932⟩,
  ⟨3386832,3684899⟩,
  ⟨3386795,3684866⟩,
  ⟨3386758,3684833⟩,
  ⟨3386721,3684800⟩,
  ⟨3386683,3684766⟩,
  ⟨3386646,3684733⟩,
  ⟨3386609,3684700⟩,
  ⟨3386572,3684667⟩,
  ⟨3386534,3684634⟩,
  ⟨3386497,3684601⟩,
  ⟨3386460,3684568⟩,
  ⟨3386422,3684535⟩,
  ⟨3386385,3684502⟩,
  ⟨3386348,3684469⟩,
  ⟨3386311,3684436⟩,
  ⟨3386273,3684403⟩,
  ⟨3386236,3684370⟩,
  ⟨3386199,3684337⟩,
  ⟨3386162,3684304⟩
]

theorem screenA353500Block15392_15424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15392 screenA353500Boundary15424 screenA353500Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15392 screenA353500Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15424_15456 : List CellEndpoint := [
  ⟨3386124,3684271⟩,
  ⟨3386087,3684238⟩,
  ⟨3386050,3684205⟩,
  ⟨3386013,3684172⟩,
  ⟨3385975,3684139⟩,
  ⟨3385938,3684106⟩,
  ⟨3385901,3684073⟩,
  ⟨3385864,3684040⟩,
  ⟨3385826,3684007⟩,
  ⟨3385789,3683974⟩,
  ⟨3385752,3683941⟩,
  ⟨3385715,3683908⟩,
  ⟨3385678,3683875⟩,
  ⟨3385640,3683842⟩,
  ⟨3385603,3683809⟩,
  ⟨3385566,3683776⟩,
  ⟨3385529,3683743⟩,
  ⟨3385491,3683710⟩,
  ⟨3385454,3683677⟩,
  ⟨3385417,3683644⟩,
  ⟨3385380,3683611⟩,
  ⟨3385343,3683578⟩,
  ⟨3385305,3683545⟩,
  ⟨3385268,3683512⟩,
  ⟨3385231,3683479⟩,
  ⟨3385194,3683446⟩,
  ⟨3385157,3683413⟩,
  ⟨3385119,3683380⟩,
  ⟨3385082,3683347⟩,
  ⟨3385045,3683314⟩,
  ⟨3385008,3683281⟩,
  ⟨3384971,3683248⟩
]

theorem screenA353500Block15424_15456 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15424 screenA353500Boundary15456 screenA353500Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15424 screenA353500Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15456_15488 : List CellEndpoint := [
  ⟨3384933,3683215⟩,
  ⟨3384896,3683182⟩,
  ⟨3384859,3683149⟩,
  ⟨3384822,3683116⟩,
  ⟨3384785,3683083⟩,
  ⟨3384747,3683050⟩,
  ⟨3384710,3683017⟩,
  ⟨3384673,3682984⟩,
  ⟨3384636,3682951⟩,
  ⟨3384599,3682918⟩,
  ⟨3384561,3682885⟩,
  ⟨3384524,3682852⟩,
  ⟨3384487,3682819⟩,
  ⟨3384450,3682786⟩,
  ⟨3384413,3682753⟩,
  ⟨3384376,3682720⟩,
  ⟨3384338,3682687⟩,
  ⟨3384301,3682654⟩,
  ⟨3384264,3682622⟩,
  ⟨3384227,3682589⟩,
  ⟨3384190,3682556⟩,
  ⟨3384153,3682523⟩,
  ⟨3384115,3682490⟩,
  ⟨3384078,3682457⟩,
  ⟨3384041,3682424⟩,
  ⟨3384004,3682391⟩,
  ⟨3383967,3682358⟩,
  ⟨3383930,3682325⟩,
  ⟨3383893,3682292⟩,
  ⟨3383855,3682259⟩,
  ⟨3383818,3682226⟩,
  ⟨3383781,3682194⟩
]

theorem screenA353500Block15456_15488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15456 screenA353500Boundary15488 screenA353500Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15456 screenA353500Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15488_15520 : List CellEndpoint := [
  ⟨3383744,3682161⟩,
  ⟨3383707,3682128⟩,
  ⟨3383670,3682095⟩,
  ⟨3383633,3682062⟩,
  ⟨3383595,3682029⟩,
  ⟨3383558,3681996⟩,
  ⟨3383521,3681963⟩,
  ⟨3383484,3681930⟩,
  ⟨3383447,3681897⟩,
  ⟨3383410,3681864⟩,
  ⟨3383373,3681832⟩,
  ⟨3383336,3681799⟩,
  ⟨3383298,3681766⟩,
  ⟨3383261,3681733⟩,
  ⟨3383224,3681700⟩,
  ⟨3383187,3681667⟩,
  ⟨3383150,3681634⟩,
  ⟨3383113,3681601⟩,
  ⟨3383076,3681568⟩,
  ⟨3383039,3681536⟩,
  ⟨3383002,3681503⟩,
  ⟨3382964,3681470⟩,
  ⟨3382927,3681437⟩,
  ⟨3382890,3681404⟩,
  ⟨3382853,3681371⟩,
  ⟨3382816,3681338⟩,
  ⟨3382779,3681306⟩,
  ⟨3382742,3681273⟩,
  ⟨3382705,3681240⟩,
  ⟨3382668,3681207⟩,
  ⟨3382631,3681174⟩,
  ⟨3382594,3681141⟩
]

theorem screenA353500Block15488_15520 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15488 screenA353500Boundary15520 screenA353500Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15488 screenA353500Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15520_15552 : List CellEndpoint := [
  ⟨3382556,3681108⟩,
  ⟨3382519,3681076⟩,
  ⟨3382482,3681043⟩,
  ⟨3382445,3681010⟩,
  ⟨3382408,3680977⟩,
  ⟨3382371,3680944⟩,
  ⟨3382334,3680911⟩,
  ⟨3382297,3680878⟩,
  ⟨3382260,3680846⟩,
  ⟨3382223,3680813⟩,
  ⟨3382186,3680780⟩,
  ⟨3382149,3680747⟩,
  ⟨3382112,3680714⟩,
  ⟨3382075,3680681⟩,
  ⟨3382038,3680649⟩,
  ⟨3382000,3680616⟩,
  ⟨3381963,3680583⟩,
  ⟨3381926,3680550⟩,
  ⟨3381889,3680517⟩,
  ⟨3381852,3680484⟩,
  ⟨3381815,3680452⟩,
  ⟨3381778,3680419⟩,
  ⟨3381741,3680386⟩,
  ⟨3381704,3680353⟩,
  ⟨3381667,3680320⟩,
  ⟨3381630,3680288⟩,
  ⟨3381593,3680255⟩,
  ⟨3381556,3680222⟩,
  ⟨3381519,3680189⟩,
  ⟨3381482,3680156⟩,
  ⟨3381445,3680124⟩,
  ⟨3381408,3680091⟩
]

theorem screenA353500Block15520_15552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15520 screenA353500Boundary15552 screenA353500Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15520 screenA353500Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15552_15584 : List CellEndpoint := [
  ⟨3381371,3680058⟩,
  ⟨3381334,3680025⟩,
  ⟨3381297,3679992⟩,
  ⟨3381260,3679960⟩,
  ⟨3381223,3679927⟩,
  ⟨3381186,3679894⟩,
  ⟨3381149,3679861⟩,
  ⟨3381112,3679829⟩,
  ⟨3381075,3679796⟩,
  ⟨3381038,3679763⟩,
  ⟨3381001,3679730⟩,
  ⟨3380964,3679697⟩,
  ⟨3380927,3679665⟩,
  ⟨3380890,3679632⟩,
  ⟨3380853,3679599⟩,
  ⟨3380816,3679566⟩,
  ⟨3380779,3679534⟩,
  ⟨3380742,3679501⟩,
  ⟨3380705,3679468⟩,
  ⟨3380668,3679435⟩,
  ⟨3380631,3679403⟩,
  ⟨3380594,3679370⟩,
  ⟨3380557,3679337⟩,
  ⟨3380520,3679304⟩,
  ⟨3380483,3679272⟩,
  ⟨3380446,3679239⟩,
  ⟨3380409,3679206⟩,
  ⟨3380372,3679173⟩,
  ⟨3380335,3679141⟩,
  ⟨3380298,3679108⟩,
  ⟨3380261,3679075⟩,
  ⟨3380224,3679042⟩
]

theorem screenA353500Block15552_15584 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15552 screenA353500Boundary15584 screenA353500Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15552 screenA353500Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15584_15616 : List CellEndpoint := [
  ⟨3380187,3679010⟩,
  ⟨3380150,3678977⟩,
  ⟨3380113,3678944⟩,
  ⟨3380076,3678911⟩,
  ⟨3380039,3678879⟩,
  ⟨3380002,3678846⟩,
  ⟨3379965,3678813⟩,
  ⟨3379929,3678780⟩,
  ⟨3379892,3678748⟩,
  ⟨3379855,3678715⟩,
  ⟨3379818,3678682⟩,
  ⟨3379781,3678650⟩,
  ⟨3379744,3678617⟩,
  ⟨3379707,3678584⟩,
  ⟨3379670,3678551⟩,
  ⟨3379633,3678519⟩,
  ⟨3379596,3678486⟩,
  ⟨3379559,3678453⟩,
  ⟨3379522,3678421⟩,
  ⟨3379485,3678388⟩,
  ⟨3379448,3678355⟩,
  ⟨3379411,3678323⟩,
  ⟨3379375,3678290⟩,
  ⟨3379338,3678257⟩,
  ⟨3379301,3678225⟩,
  ⟨3379264,3678192⟩,
  ⟨3379227,3678159⟩,
  ⟨3379190,3678126⟩,
  ⟨3379153,3678094⟩,
  ⟨3379116,3678061⟩,
  ⟨3379079,3678028⟩,
  ⟨3379042,3677996⟩
]

theorem screenA353500Block15584_15616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15584 screenA353500Boundary15616 screenA353500Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15584 screenA353500Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15616_15648 : List CellEndpoint := [
  ⟨3379005,3677963⟩,
  ⟨3378968,3677930⟩,
  ⟨3378932,3677898⟩,
  ⟨3378895,3677865⟩,
  ⟨3378858,3677832⟩,
  ⟨3378821,3677800⟩,
  ⟨3378784,3677767⟩,
  ⟨3378747,3677734⟩,
  ⟨3378710,3677702⟩,
  ⟨3378673,3677669⟩,
  ⟨3378636,3677636⟩,
  ⟨3378600,3677604⟩,
  ⟨3378563,3677571⟩,
  ⟨3378526,3677538⟩,
  ⟨3378489,3677506⟩,
  ⟨3378452,3677473⟩,
  ⟨3378415,3677440⟩,
  ⟨3378378,3677408⟩,
  ⟨3378341,3677375⟩,
  ⟨3378304,3677343⟩,
  ⟨3378268,3677310⟩,
  ⟨3378231,3677277⟩,
  ⟨3378194,3677245⟩,
  ⟨3378157,3677212⟩,
  ⟨3378120,3677179⟩,
  ⟨3378083,3677147⟩,
  ⟨3378046,3677114⟩,
  ⟨3378010,3677081⟩,
  ⟨3377973,3677049⟩,
  ⟨3377936,3677016⟩,
  ⟨3377899,3676984⟩,
  ⟨3377862,3676951⟩
]

theorem screenA353500Block15616_15648 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15616 screenA353500Boundary15648 screenA353500Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15616 screenA353500Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15648_15680 : List CellEndpoint := [
  ⟨3377825,3676918⟩,
  ⟨3377788,3676886⟩,
  ⟨3377752,3676853⟩,
  ⟨3377715,3676821⟩,
  ⟨3377678,3676788⟩,
  ⟨3377641,3676755⟩,
  ⟨3377604,3676723⟩,
  ⟨3377567,3676690⟩,
  ⟨3377531,3676657⟩,
  ⟨3377494,3676625⟩,
  ⟨3377457,3676592⟩,
  ⟨3377420,3676560⟩,
  ⟨3377383,3676527⟩,
  ⟨3377346,3676495⟩,
  ⟨3377310,3676462⟩,
  ⟨3377273,3676429⟩,
  ⟨3377236,3676397⟩,
  ⟨3377199,3676364⟩,
  ⟨3377162,3676332⟩,
  ⟨3377126,3676299⟩,
  ⟨3377089,3676266⟩,
  ⟨3377052,3676234⟩,
  ⟨3377015,3676201⟩,
  ⟨3376978,3676169⟩,
  ⟨3376941,3676136⟩,
  ⟨3376905,3676104⟩,
  ⟨3376868,3676071⟩,
  ⟨3376831,3676038⟩,
  ⟨3376794,3676006⟩,
  ⟨3376757,3675973⟩,
  ⟨3376721,3675941⟩,
  ⟨3376684,3675908⟩
]

theorem screenA353500Block15648_15680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15648 screenA353500Boundary15680 screenA353500Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15648 screenA353500Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15680_15712 : List CellEndpoint := [
  ⟨3376647,3675876⟩,
  ⟨3376610,3675843⟩,
  ⟨3376574,3675810⟩,
  ⟨3376537,3675778⟩,
  ⟨3376500,3675745⟩,
  ⟨3376463,3675713⟩,
  ⟨3376426,3675680⟩,
  ⟨3376390,3675648⟩,
  ⟨3376353,3675615⟩,
  ⟨3376316,3675583⟩,
  ⟨3376279,3675550⟩,
  ⟨3376243,3675518⟩,
  ⟨3376206,3675485⟩,
  ⟨3376169,3675452⟩,
  ⟨3376132,3675420⟩,
  ⟨3376095,3675387⟩,
  ⟨3376059,3675355⟩,
  ⟨3376022,3675322⟩,
  ⟨3375985,3675290⟩,
  ⟨3375948,3675257⟩,
  ⟨3375912,3675225⟩,
  ⟨3375875,3675192⟩,
  ⟨3375838,3675160⟩,
  ⟨3375801,3675127⟩,
  ⟨3375765,3675095⟩,
  ⟨3375728,3675062⟩,
  ⟨3375691,3675030⟩,
  ⟨3375654,3674997⟩,
  ⟨3375618,3674965⟩,
  ⟨3375581,3674932⟩,
  ⟨3375544,3674900⟩,
  ⟨3375507,3674867⟩
]

theorem screenA353500Block15680_15712 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15680 screenA353500Boundary15712 screenA353500Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15680 screenA353500Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15712_15744 : List CellEndpoint := [
  ⟨3375471,3674835⟩,
  ⟨3375434,3674802⟩,
  ⟨3375397,3674770⟩,
  ⟨3375361,3674737⟩,
  ⟨3375324,3674705⟩,
  ⟨3375287,3674672⟩,
  ⟨3375250,3674640⟩,
  ⟨3375214,3674607⟩,
  ⟨3375177,3674575⟩,
  ⟨3375140,3674542⟩,
  ⟨3375103,3674510⟩,
  ⟨3375067,3674477⟩,
  ⟨3375030,3674445⟩,
  ⟨3374993,3674412⟩,
  ⟨3374957,3674380⟩,
  ⟨3374920,3674347⟩,
  ⟨3374883,3674315⟩,
  ⟨3374846,3674282⟩,
  ⟨3374810,3674250⟩,
  ⟨3374773,3674217⟩,
  ⟨3374736,3674185⟩,
  ⟨3374700,3674153⟩,
  ⟨3374663,3674120⟩,
  ⟨3374626,3674088⟩,
  ⟨3374590,3674055⟩,
  ⟨3374553,3674023⟩,
  ⟨3374516,3673990⟩,
  ⟨3374480,3673958⟩,
  ⟨3374443,3673925⟩,
  ⟨3374406,3673893⟩,
  ⟨3374369,3673860⟩,
  ⟨3374333,3673828⟩
]

theorem screenA353500Block15712_15744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15712 screenA353500Boundary15744 screenA353500Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15712 screenA353500Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15744_15776 : List CellEndpoint := [
  ⟨3374296,3673796⟩,
  ⟨3374259,3673763⟩,
  ⟨3374223,3673731⟩,
  ⟨3374186,3673698⟩,
  ⟨3374149,3673666⟩,
  ⟨3374113,3673633⟩,
  ⟨3374076,3673601⟩,
  ⟨3374039,3673568⟩,
  ⟨3374003,3673536⟩,
  ⟨3373966,3673504⟩,
  ⟨3373929,3673471⟩,
  ⟨3373893,3673439⟩,
  ⟨3373856,3673406⟩,
  ⟨3373819,3673374⟩,
  ⟨3373783,3673342⟩,
  ⟨3373746,3673309⟩,
  ⟨3373710,3673277⟩,
  ⟨3373673,3673244⟩,
  ⟨3373636,3673212⟩,
  ⟨3373600,3673179⟩,
  ⟨3373563,3673147⟩,
  ⟨3373526,3673115⟩,
  ⟨3373490,3673082⟩,
  ⟨3373453,3673050⟩,
  ⟨3373416,3673017⟩,
  ⟨3373380,3672985⟩,
  ⟨3373343,3672953⟩,
  ⟨3373307,3672920⟩,
  ⟨3373270,3672888⟩,
  ⟨3373233,3672855⟩,
  ⟨3373197,3672823⟩,
  ⟨3373160,3672791⟩
]

theorem screenA353500Block15744_15776 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15744 screenA353500Boundary15776 screenA353500Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15744 screenA353500Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15776_15808 : List CellEndpoint := [
  ⟨3373123,3672758⟩,
  ⟨3373087,3672726⟩,
  ⟨3373050,3672694⟩,
  ⟨3373014,3672661⟩,
  ⟨3372977,3672629⟩,
  ⟨3372940,3672596⟩,
  ⟨3372904,3672564⟩,
  ⟨3372867,3672532⟩,
  ⟨3372830,3672499⟩,
  ⟨3372794,3672467⟩,
  ⟨3372757,3672435⟩,
  ⟨3372721,3672402⟩,
  ⟨3372684,3672370⟩,
  ⟨3372647,3672337⟩,
  ⟨3372611,3672305⟩,
  ⟨3372574,3672273⟩,
  ⟨3372538,3672240⟩,
  ⟨3372501,3672208⟩,
  ⟨3372464,3672176⟩,
  ⟨3372428,3672143⟩,
  ⟨3372391,3672111⟩,
  ⟨3372355,3672079⟩,
  ⟨3372318,3672046⟩,
  ⟨3372281,3672014⟩,
  ⟨3372245,3671982⟩,
  ⟨3372208,3671949⟩,
  ⟨3372172,3671917⟩,
  ⟨3372135,3671885⟩,
  ⟨3372099,3671852⟩,
  ⟨3372062,3671820⟩,
  ⟨3372025,3671788⟩,
  ⟨3371989,3671755⟩
]

theorem screenA353500Block15776_15808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15776 screenA353500Boundary15808 screenA353500Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15776 screenA353500Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15808_15840 : List CellEndpoint := [
  ⟨3371952,3671723⟩,
  ⟨3371916,3671691⟩,
  ⟨3371879,3671658⟩,
  ⟨3371843,3671626⟩,
  ⟨3371806,3671594⟩,
  ⟨3371770,3671561⟩,
  ⟨3371733,3671529⟩,
  ⟨3371696,3671497⟩,
  ⟨3371660,3671464⟩,
  ⟨3371623,3671432⟩,
  ⟨3371587,3671400⟩,
  ⟨3371550,3671367⟩,
  ⟨3371514,3671335⟩,
  ⟨3371477,3671303⟩,
  ⟨3371441,3671271⟩,
  ⟨3371404,3671238⟩,
  ⟨3371368,3671206⟩,
  ⟨3371331,3671174⟩,
  ⟨3371294,3671141⟩,
  ⟨3371258,3671109⟩,
  ⟨3371221,3671077⟩,
  ⟨3371185,3671044⟩,
  ⟨3371148,3671012⟩,
  ⟨3371112,3670980⟩,
  ⟨3371075,3670948⟩,
  ⟨3371039,3670915⟩,
  ⟨3371002,3670883⟩,
  ⟨3370966,3670851⟩,
  ⟨3370929,3670818⟩,
  ⟨3370893,3670786⟩,
  ⟨3370856,3670754⟩,
  ⟨3370820,3670722⟩
]

theorem screenA353500Block15808_15840 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15808 screenA353500Boundary15840 screenA353500Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15808 screenA353500Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15840_15872 : List CellEndpoint := [
  ⟨3370783,3670689⟩,
  ⟨3370747,3670657⟩,
  ⟨3370710,3670625⟩,
  ⟨3370674,3670593⟩,
  ⟨3370637,3670560⟩,
  ⟨3370601,3670528⟩,
  ⟨3370564,3670496⟩,
  ⟨3370528,3670464⟩,
  ⟨3370491,3670431⟩,
  ⟨3370455,3670399⟩,
  ⟨3370418,3670367⟩,
  ⟨3370382,3670334⟩,
  ⟨3370345,3670302⟩,
  ⟨3370309,3670270⟩,
  ⟨3370272,3670238⟩,
  ⟨3370236,3670206⟩,
  ⟨3370199,3670173⟩,
  ⟨3370163,3670141⟩,
  ⟨3370126,3670109⟩,
  ⟨3370090,3670077⟩,
  ⟨3370053,3670044⟩,
  ⟨3370017,3670012⟩,
  ⟨3369980,3669980⟩,
  ⟨3369944,3669948⟩,
  ⟨3369907,3669915⟩,
  ⟨3369871,3669883⟩,
  ⟨3369835,3669851⟩,
  ⟨3369798,3669819⟩,
  ⟨3369762,3669787⟩,
  ⟨3369725,3669754⟩,
  ⟨3369689,3669722⟩,
  ⟨3369652,3669690⟩
]

theorem screenA353500Block15840_15872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15840 screenA353500Boundary15872 screenA353500Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 15840 screenA353500Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows15360_15424 : List CellEndpoint := screenA353500Rows15360_15392++screenA353500Rows15392_15424
theorem screenA353500Block15360_15424 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15360 screenA353500Boundary15424 screenA353500Rows15360_15424 :=
  screenA353500Block15360_15392.append screenA353500Block15392_15424

def screenA353500Rows15424_15488 : List CellEndpoint := screenA353500Rows15424_15456++screenA353500Rows15456_15488
theorem screenA353500Block15424_15488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15424 screenA353500Boundary15488 screenA353500Rows15424_15488 :=
  screenA353500Block15424_15456.append screenA353500Block15456_15488

def screenA353500Rows15360_15488 : List CellEndpoint := screenA353500Rows15360_15424++screenA353500Rows15424_15488
theorem screenA353500Block15360_15488 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15360 screenA353500Boundary15488 screenA353500Rows15360_15488 :=
  screenA353500Block15360_15424.append screenA353500Block15424_15488

def screenA353500Rows15488_15552 : List CellEndpoint := screenA353500Rows15488_15520++screenA353500Rows15520_15552
theorem screenA353500Block15488_15552 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15488 screenA353500Boundary15552 screenA353500Rows15488_15552 :=
  screenA353500Block15488_15520.append screenA353500Block15520_15552

def screenA353500Rows15552_15616 : List CellEndpoint := screenA353500Rows15552_15584++screenA353500Rows15584_15616
theorem screenA353500Block15552_15616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15552 screenA353500Boundary15616 screenA353500Rows15552_15616 :=
  screenA353500Block15552_15584.append screenA353500Block15584_15616

def screenA353500Rows15488_15616 : List CellEndpoint := screenA353500Rows15488_15552++screenA353500Rows15552_15616
theorem screenA353500Block15488_15616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15488 screenA353500Boundary15616 screenA353500Rows15488_15616 :=
  screenA353500Block15488_15552.append screenA353500Block15552_15616

def screenA353500Rows15360_15616 : List CellEndpoint := screenA353500Rows15360_15488++screenA353500Rows15488_15616
theorem screenA353500Block15360_15616 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15360 screenA353500Boundary15616 screenA353500Rows15360_15616 :=
  screenA353500Block15360_15488.append screenA353500Block15488_15616

def screenA353500Rows15616_15680 : List CellEndpoint := screenA353500Rows15616_15648++screenA353500Rows15648_15680
theorem screenA353500Block15616_15680 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15616 screenA353500Boundary15680 screenA353500Rows15616_15680 :=
  screenA353500Block15616_15648.append screenA353500Block15648_15680

def screenA353500Rows15680_15744 : List CellEndpoint := screenA353500Rows15680_15712++screenA353500Rows15712_15744
theorem screenA353500Block15680_15744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15680 screenA353500Boundary15744 screenA353500Rows15680_15744 :=
  screenA353500Block15680_15712.append screenA353500Block15712_15744

def screenA353500Rows15616_15744 : List CellEndpoint := screenA353500Rows15616_15680++screenA353500Rows15680_15744
theorem screenA353500Block15616_15744 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15616 screenA353500Boundary15744 screenA353500Rows15616_15744 :=
  screenA353500Block15616_15680.append screenA353500Block15680_15744

def screenA353500Rows15744_15808 : List CellEndpoint := screenA353500Rows15744_15776++screenA353500Rows15776_15808
theorem screenA353500Block15744_15808 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15744 screenA353500Boundary15808 screenA353500Rows15744_15808 :=
  screenA353500Block15744_15776.append screenA353500Block15776_15808

def screenA353500Rows15808_15872 : List CellEndpoint := screenA353500Rows15808_15840++screenA353500Rows15840_15872
theorem screenA353500Block15808_15872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15808 screenA353500Boundary15872 screenA353500Rows15808_15872 :=
  screenA353500Block15808_15840.append screenA353500Block15840_15872

def screenA353500Rows15744_15872 : List CellEndpoint := screenA353500Rows15744_15808++screenA353500Rows15808_15872
theorem screenA353500Block15744_15872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15744 screenA353500Boundary15872 screenA353500Rows15744_15872 :=
  screenA353500Block15744_15808.append screenA353500Block15808_15872

def screenA353500Rows15616_15872 : List CellEndpoint := screenA353500Rows15616_15744++screenA353500Rows15744_15872
theorem screenA353500Block15616_15872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15616 screenA353500Boundary15872 screenA353500Rows15616_15872 :=
  screenA353500Block15616_15744.append screenA353500Block15744_15872

def screenA353500Rows15360_15872 : List CellEndpoint := screenA353500Rows15360_15616++screenA353500Rows15616_15872
theorem screenA353500Block15360_15872 : GridCertificateBlock screenA353500Parameters screenA353500Boundary15360 screenA353500Boundary15872 screenA353500Rows15360_15872 :=
  screenA353500Block15360_15616.append screenA353500Block15616_15872

end V8.RealModel.ScreenGrid
