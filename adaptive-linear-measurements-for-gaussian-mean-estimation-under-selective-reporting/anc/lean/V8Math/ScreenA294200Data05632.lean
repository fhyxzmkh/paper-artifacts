import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows05632_05664 : List CellEndpoint := [
  ⟨3863582,4124039⟩,
  ⟨3863495,4123958⟩,
  ⟨3863408,4123876⟩,
  ⟨3863322,4123794⟩,
  ⟨3863235,4123713⟩,
  ⟨3863148,4123631⟩,
  ⟨3863062,4123549⟩,
  ⟨3862975,4123468⟩,
  ⟨3862888,4123386⟩,
  ⟨3862802,4123304⟩,
  ⟨3862715,4123223⟩,
  ⟨3862629,4123141⟩,
  ⟨3862542,4123059⟩,
  ⟨3862456,4122978⟩,
  ⟨3862369,4122896⟩,
  ⟨3862282,4122815⟩,
  ⟨3862196,4122733⟩,
  ⟨3862109,4122652⟩,
  ⟨3862023,4122570⟩,
  ⟨3861937,4122489⟩,
  ⟨3861850,4122407⟩,
  ⟨3861764,4122326⟩,
  ⟨3861677,4122244⟩,
  ⟨3861591,4122163⟩,
  ⟨3861504,4122081⟩,
  ⟨3861418,4122000⟩,
  ⟨3861332,4121918⟩,
  ⟨3861245,4121837⟩,
  ⟨3861159,4121756⟩,
  ⟨3861073,4121674⟩,
  ⟨3860986,4121593⟩,
  ⟨3860900,4121511⟩
]

theorem screenA294200Block05632_05664 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05632 screenA294200Boundary05664 screenA294200Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5632 screenA294200Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05664_05696 : List CellEndpoint := [
  ⟨3860814,4121430⟩,
  ⟨3860727,4121349⟩,
  ⟨3860641,4121268⟩,
  ⟨3860555,4121186⟩,
  ⟨3860469,4121105⟩,
  ⟨3860382,4121024⟩,
  ⟨3860296,4120942⟩,
  ⟨3860210,4120861⟩,
  ⟨3860124,4120780⟩,
  ⟨3860038,4120699⟩,
  ⟨3859951,4120617⟩,
  ⟨3859865,4120536⟩,
  ⟨3859779,4120455⟩,
  ⟨3859693,4120374⟩,
  ⟨3859607,4120293⟩,
  ⟨3859521,4120212⟩,
  ⟨3859435,4120130⟩,
  ⟨3859349,4120049⟩,
  ⟨3859263,4119968⟩,
  ⟨3859177,4119887⟩,
  ⟨3859091,4119806⟩,
  ⟨3859005,4119725⟩,
  ⟨3858919,4119644⟩,
  ⟨3858833,4119563⟩,
  ⟨3858747,4119482⟩,
  ⟨3858661,4119401⟩,
  ⟨3858575,4119320⟩,
  ⟨3858489,4119239⟩,
  ⟨3858403,4119158⟩,
  ⟨3858317,4119077⟩,
  ⟨3858231,4118996⟩,
  ⟨3858145,4118915⟩
]

theorem screenA294200Block05664_05696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05664 screenA294200Boundary05696 screenA294200Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5664 screenA294200Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05696_05728 : List CellEndpoint := [
  ⟨3858059,4118834⟩,
  ⟨3857973,4118753⟩,
  ⟨3857888,4118672⟩,
  ⟨3857802,4118591⟩,
  ⟨3857716,4118510⟩,
  ⟨3857630,4118430⟩,
  ⟨3857544,4118349⟩,
  ⟨3857459,4118268⟩,
  ⟨3857373,4118187⟩,
  ⟨3857287,4118106⟩,
  ⟨3857201,4118025⟩,
  ⟨3857116,4117945⟩,
  ⟨3857030,4117864⟩,
  ⟨3856944,4117783⟩,
  ⟨3856859,4117702⟩,
  ⟨3856773,4117622⟩,
  ⟨3856687,4117541⟩,
  ⟨3856602,4117460⟩,
  ⟨3856516,4117380⟩,
  ⟨3856430,4117299⟩,
  ⟨3856345,4117218⟩,
  ⟨3856259,4117138⟩,
  ⟨3856174,4117057⟩,
  ⟨3856088,4116976⟩,
  ⟨3856002,4116896⟩,
  ⟨3855917,4116815⟩,
  ⟨3855831,4116734⟩,
  ⟨3855746,4116654⟩,
  ⟨3855660,4116573⟩,
  ⟨3855575,4116493⟩,
  ⟨3855489,4116412⟩,
  ⟨3855404,4116332⟩
]

theorem screenA294200Block05696_05728 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05696 screenA294200Boundary05728 screenA294200Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5696 screenA294200Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05728_05760 : List CellEndpoint := [
  ⟨3855319,4116251⟩,
  ⟨3855233,4116171⟩,
  ⟨3855148,4116090⟩,
  ⟨3855062,4116010⟩,
  ⟨3854977,4115929⟩,
  ⟨3854892,4115849⟩,
  ⟨3854806,4115768⟩,
  ⟨3854721,4115688⟩,
  ⟨3854636,4115607⟩,
  ⟨3854550,4115527⟩,
  ⟨3854465,4115447⟩,
  ⟨3854380,4115366⟩,
  ⟨3854294,4115286⟩,
  ⟨3854209,4115205⟩,
  ⟨3854124,4115125⟩,
  ⟨3854039,4115045⟩,
  ⟨3853953,4114964⟩,
  ⟨3853868,4114884⟩,
  ⟨3853783,4114804⟩,
  ⟨3853698,4114724⟩,
  ⟨3853612,4114643⟩,
  ⟨3853527,4114563⟩,
  ⟨3853442,4114483⟩,
  ⟨3853357,4114403⟩,
  ⟨3853272,4114322⟩,
  ⟨3853187,4114242⟩,
  ⟨3853102,4114162⟩,
  ⟨3853017,4114082⟩,
  ⟨3852932,4114002⟩,
  ⟨3852846,4113921⟩,
  ⟨3852761,4113841⟩,
  ⟨3852676,4113761⟩
]

theorem screenA294200Block05728_05760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05728 screenA294200Boundary05760 screenA294200Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5728 screenA294200Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05760_05792 : List CellEndpoint := [
  ⟨3852591,4113681⟩,
  ⟨3852506,4113601⟩,
  ⟨3852421,4113521⟩,
  ⟨3852336,4113441⟩,
  ⟨3852251,4113361⟩,
  ⟨3852166,4113281⟩,
  ⟨3852082,4113201⟩,
  ⟨3851997,4113121⟩,
  ⟨3851912,4113040⟩,
  ⟨3851827,4112960⟩,
  ⟨3851742,4112880⟩,
  ⟨3851657,4112800⟩,
  ⟨3851572,4112721⟩,
  ⟨3851487,4112641⟩,
  ⟨3851402,4112561⟩,
  ⟨3851318,4112481⟩,
  ⟨3851233,4112401⟩,
  ⟨3851148,4112321⟩,
  ⟨3851063,4112241⟩,
  ⟨3850978,4112161⟩,
  ⟨3850894,4112081⟩,
  ⟨3850809,4112001⟩,
  ⟨3850724,4111922⟩,
  ⟨3850639,4111842⟩,
  ⟨3850555,4111762⟩,
  ⟨3850470,4111682⟩,
  ⟨3850385,4111602⟩,
  ⟨3850301,4111522⟩,
  ⟨3850216,4111443⟩,
  ⟨3850131,4111363⟩,
  ⟨3850047,4111283⟩,
  ⟨3849962,4111203⟩
]

theorem screenA294200Block05760_05792 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05760 screenA294200Boundary05792 screenA294200Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5760 screenA294200Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05792_05824 : List CellEndpoint := [
  ⟨3849877,4111124⟩,
  ⟨3849793,4111044⟩,
  ⟨3849708,4110964⟩,
  ⟨3849624,4110885⟩,
  ⟨3849539,4110805⟩,
  ⟨3849455,4110725⟩,
  ⟨3849370,4110646⟩,
  ⟨3849286,4110566⟩,
  ⟨3849201,4110486⟩,
  ⟨3849117,4110407⟩,
  ⟨3849032,4110327⟩,
  ⟨3848948,4110248⟩,
  ⟨3848863,4110168⟩,
  ⟨3848779,4110088⟩,
  ⟨3848694,4110009⟩,
  ⟨3848610,4109929⟩,
  ⟨3848525,4109850⟩,
  ⟨3848441,4109770⟩,
  ⟨3848357,4109691⟩,
  ⟨3848272,4109611⟩,
  ⟨3848188,4109532⟩,
  ⟨3848104,4109452⟩,
  ⟨3848019,4109373⟩,
  ⟨3847935,4109294⟩,
  ⟨3847851,4109214⟩,
  ⟨3847766,4109135⟩,
  ⟨3847682,4109055⟩,
  ⟨3847598,4108976⟩,
  ⟨3847514,4108896⟩,
  ⟨3847429,4108817⟩,
  ⟨3847345,4108738⟩,
  ⟨3847261,4108658⟩
]

theorem screenA294200Block05792_05824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05792 screenA294200Boundary05824 screenA294200Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5792 screenA294200Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05824_05856 : List CellEndpoint := [
  ⟨3847177,4108579⟩,
  ⟨3847093,4108500⟩,
  ⟨3847008,4108420⟩,
  ⟨3846924,4108341⟩,
  ⟨3846840,4108262⟩,
  ⟨3846756,4108183⟩,
  ⟨3846672,4108103⟩,
  ⟨3846588,4108024⟩,
  ⟨3846504,4107945⟩,
  ⟨3846420,4107866⟩,
  ⟨3846335,4107786⟩,
  ⟨3846251,4107707⟩,
  ⟨3846167,4107628⟩,
  ⟨3846083,4107549⟩,
  ⟨3845999,4107470⟩,
  ⟨3845915,4107391⟩,
  ⟨3845831,4107311⟩,
  ⟨3845747,4107232⟩,
  ⟨3845663,4107153⟩,
  ⟨3845579,4107074⟩,
  ⟨3845495,4106995⟩,
  ⟨3845411,4106916⟩,
  ⟨3845328,4106837⟩,
  ⟨3845244,4106758⟩,
  ⟨3845160,4106679⟩,
  ⟨3845076,4106600⟩,
  ⟨3844992,4106521⟩,
  ⟨3844908,4106442⟩,
  ⟨3844824,4106363⟩,
  ⟨3844741,4106284⟩,
  ⟨3844657,4106205⟩,
  ⟨3844573,4106126⟩
]

theorem screenA294200Block05824_05856 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05824 screenA294200Boundary05856 screenA294200Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5824 screenA294200Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05856_05888 : List CellEndpoint := [
  ⟨3844489,4106047⟩,
  ⟨3844405,4105968⟩,
  ⟨3844322,4105889⟩,
  ⟨3844238,4105810⟩,
  ⟨3844154,4105731⟩,
  ⟨3844070,4105652⟩,
  ⟨3843987,4105574⟩,
  ⟨3843903,4105495⟩,
  ⟨3843819,4105416⟩,
  ⟨3843736,4105337⟩,
  ⟨3843652,4105258⟩,
  ⟨3843568,4105179⟩,
  ⟨3843485,4105101⟩,
  ⟨3843401,4105022⟩,
  ⟨3843317,4104943⟩,
  ⟨3843234,4104864⟩,
  ⟨3843150,4104786⟩,
  ⟨3843067,4104707⟩,
  ⟨3842983,4104628⟩,
  ⟨3842899,4104549⟩,
  ⟨3842816,4104471⟩,
  ⟨3842732,4104392⟩,
  ⟨3842649,4104313⟩,
  ⟨3842565,4104235⟩,
  ⟨3842482,4104156⟩,
  ⟨3842398,4104077⟩,
  ⟨3842315,4103999⟩,
  ⟨3842231,4103920⟩,
  ⟨3842148,4103842⟩,
  ⟨3842065,4103763⟩,
  ⟨3841981,4103684⟩,
  ⟨3841898,4103606⟩
]

theorem screenA294200Block05856_05888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05856 screenA294200Boundary05888 screenA294200Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5856 screenA294200Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05888_05920 : List CellEndpoint := [
  ⟨3841814,4103527⟩,
  ⟨3841731,4103449⟩,
  ⟨3841648,4103370⟩,
  ⟨3841564,4103292⟩,
  ⟨3841481,4103213⟩,
  ⟨3841398,4103135⟩,
  ⟨3841314,4103056⟩,
  ⟨3841231,4102978⟩,
  ⟨3841148,4102899⟩,
  ⟨3841064,4102821⟩,
  ⟨3840981,4102742⟩,
  ⟨3840898,4102664⟩,
  ⟨3840815,4102586⟩,
  ⟨3840731,4102507⟩,
  ⟨3840648,4102429⟩,
  ⟨3840565,4102350⟩,
  ⟨3840482,4102272⟩,
  ⟨3840399,4102194⟩,
  ⟨3840315,4102115⟩,
  ⟨3840232,4102037⟩,
  ⟨3840149,4101959⟩,
  ⟨3840066,4101880⟩,
  ⟨3839983,4101802⟩,
  ⟨3839900,4101724⟩,
  ⟨3839817,4101646⟩,
  ⟨3839734,4101567⟩,
  ⟨3839651,4101489⟩,
  ⟨3839567,4101411⟩,
  ⟨3839484,4101333⟩,
  ⟨3839401,4101254⟩,
  ⟨3839318,4101176⟩,
  ⟨3839235,4101098⟩
]

theorem screenA294200Block05888_05920 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05888 screenA294200Boundary05920 screenA294200Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5888 screenA294200Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05920_05952 : List CellEndpoint := [
  ⟨3839152,4101020⟩,
  ⟨3839069,4100942⟩,
  ⟨3838986,4100864⟩,
  ⟨3838903,4100785⟩,
  ⟨3838821,4100707⟩,
  ⟨3838738,4100629⟩,
  ⟨3838655,4100551⟩,
  ⟨3838572,4100473⟩,
  ⟨3838489,4100395⟩,
  ⟨3838406,4100317⟩,
  ⟨3838323,4100239⟩,
  ⟨3838240,4100161⟩,
  ⟨3838157,4100083⟩,
  ⟨3838075,4100005⟩,
  ⟨3837992,4099927⟩,
  ⟨3837909,4099849⟩,
  ⟨3837826,4099771⟩,
  ⟨3837743,4099693⟩,
  ⟨3837661,4099615⟩,
  ⟨3837578,4099537⟩,
  ⟨3837495,4099459⟩,
  ⟨3837412,4099381⟩,
  ⟨3837330,4099303⟩,
  ⟨3837247,4099225⟩,
  ⟨3837164,4099147⟩,
  ⟨3837082,4099069⟩,
  ⟨3836999,4098992⟩,
  ⟨3836916,4098914⟩,
  ⟨3836834,4098836⟩,
  ⟨3836751,4098758⟩,
  ⟨3836668,4098680⟩,
  ⟨3836586,4098602⟩
]

theorem screenA294200Block05920_05952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05920 screenA294200Boundary05952 screenA294200Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5920 screenA294200Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05952_05984 : List CellEndpoint := [
  ⟨3836503,4098525⟩,
  ⟨3836420,4098447⟩,
  ⟨3836338,4098369⟩,
  ⟨3836255,4098291⟩,
  ⟨3836173,4098214⟩,
  ⟨3836090,4098136⟩,
  ⟨3836008,4098058⟩,
  ⟨3835925,4097980⟩,
  ⟨3835843,4097903⟩,
  ⟨3835760,4097825⟩,
  ⟨3835678,4097747⟩,
  ⟨3835595,4097670⟩,
  ⟨3835513,4097592⟩,
  ⟨3835430,4097514⟩,
  ⟨3835348,4097437⟩,
  ⟨3835266,4097359⟩,
  ⟨3835183,4097281⟩,
  ⟨3835101,4097204⟩,
  ⟨3835018,4097126⟩,
  ⟨3834936,4097049⟩,
  ⟨3834854,4096971⟩,
  ⟨3834771,4096894⟩,
  ⟨3834689,4096816⟩,
  ⟨3834607,4096739⟩,
  ⟨3834524,4096661⟩,
  ⟨3834442,4096583⟩,
  ⟨3834360,4096506⟩,
  ⟨3834277,4096429⟩,
  ⟨3834195,4096351⟩,
  ⟨3834113,4096274⟩,
  ⟨3834031,4096196⟩,
  ⟨3833949,4096119⟩
]

theorem screenA294200Block05952_05984 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05952 screenA294200Boundary05984 screenA294200Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5952 screenA294200Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05984_06016 : List CellEndpoint := [
  ⟨3833866,4096041⟩,
  ⟨3833784,4095964⟩,
  ⟨3833702,4095886⟩,
  ⟨3833620,4095809⟩,
  ⟨3833538,4095732⟩,
  ⟨3833455,4095654⟩,
  ⟨3833373,4095577⟩,
  ⟨3833291,4095500⟩,
  ⟨3833209,4095422⟩,
  ⟨3833127,4095345⟩,
  ⟨3833045,4095268⟩,
  ⟨3832963,4095190⟩,
  ⟨3832881,4095113⟩,
  ⟨3832799,4095036⟩,
  ⟨3832717,4094959⟩,
  ⟨3832635,4094881⟩,
  ⟨3832553,4094804⟩,
  ⟨3832471,4094727⟩,
  ⟨3832389,4094650⟩,
  ⟨3832307,4094572⟩,
  ⟨3832225,4094495⟩,
  ⟨3832143,4094418⟩,
  ⟨3832061,4094341⟩,
  ⟨3831979,4094264⟩,
  ⟨3831897,4094187⟩,
  ⟨3831815,4094110⟩,
  ⟨3831733,4094032⟩,
  ⟨3831651,4093955⟩,
  ⟨3831569,4093878⟩,
  ⟨3831487,4093801⟩,
  ⟨3831406,4093724⟩,
  ⟨3831324,4093647⟩
]

theorem screenA294200Block05984_06016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05984 screenA294200Boundary06016 screenA294200Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 5984 screenA294200Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06016_06048 : List CellEndpoint := [
  ⟨3831242,4093570⟩,
  ⟨3831160,4093493⟩,
  ⟨3831078,4093416⟩,
  ⟨3830996,4093339⟩,
  ⟨3830915,4093262⟩,
  ⟨3830833,4093185⟩,
  ⟨3830751,4093108⟩,
  ⟨3830669,4093031⟩,
  ⟨3830588,4092954⟩,
  ⟨3830506,4092877⟩,
  ⟨3830424,4092800⟩,
  ⟨3830343,4092723⟩,
  ⟨3830261,4092646⟩,
  ⟨3830179,4092569⟩,
  ⟨3830098,4092492⟩,
  ⟨3830016,4092415⟩,
  ⟨3829934,4092339⟩,
  ⟨3829853,4092262⟩,
  ⟨3829771,4092185⟩,
  ⟨3829689,4092108⟩,
  ⟨3829608,4092031⟩,
  ⟨3829526,4091954⟩,
  ⟨3829445,4091878⟩,
  ⟨3829363,4091801⟩,
  ⟨3829282,4091724⟩,
  ⟨3829200,4091647⟩,
  ⟨3829119,4091571⟩,
  ⟨3829037,4091494⟩,
  ⟨3828956,4091417⟩,
  ⟨3828874,4091340⟩,
  ⟨3828793,4091264⟩,
  ⟨3828711,4091187⟩
]

theorem screenA294200Block06016_06048 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06016 screenA294200Boundary06048 screenA294200Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6016 screenA294200Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06048_06080 : List CellEndpoint := [
  ⟨3828630,4091110⟩,
  ⟨3828548,4091034⟩,
  ⟨3828467,4090957⟩,
  ⟨3828385,4090880⟩,
  ⟨3828304,4090804⟩,
  ⟨3828223,4090727⟩,
  ⟨3828141,4090650⟩,
  ⟨3828060,4090574⟩,
  ⟨3827979,4090497⟩,
  ⟨3827897,4090421⟩,
  ⟨3827816,4090344⟩,
  ⟨3827735,4090267⟩,
  ⟨3827653,4090191⟩,
  ⟨3827572,4090114⟩,
  ⟨3827491,4090038⟩,
  ⟨3827409,4089961⟩,
  ⟨3827328,4089885⟩,
  ⟨3827247,4089808⟩,
  ⟨3827166,4089732⟩,
  ⟨3827084,4089655⟩,
  ⟨3827003,4089579⟩,
  ⟨3826922,4089502⟩,
  ⟨3826841,4089426⟩,
  ⟨3826760,4089350⟩,
  ⟨3826679,4089273⟩,
  ⟨3826597,4089197⟩,
  ⟨3826516,4089120⟩,
  ⟨3826435,4089044⟩,
  ⟨3826354,4088968⟩,
  ⟨3826273,4088891⟩,
  ⟨3826192,4088815⟩,
  ⟨3826111,4088739⟩
]

theorem screenA294200Block06048_06080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06048 screenA294200Boundary06080 screenA294200Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6048 screenA294200Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06080_06112 : List CellEndpoint := [
  ⟨3826030,4088662⟩,
  ⟨3825949,4088586⟩,
  ⟨3825868,4088510⟩,
  ⟨3825786,4088433⟩,
  ⟨3825705,4088357⟩,
  ⟨3825624,4088281⟩,
  ⟨3825543,4088205⟩,
  ⟨3825462,4088128⟩,
  ⟨3825382,4088052⟩,
  ⟨3825301,4087976⟩,
  ⟨3825220,4087900⟩,
  ⟨3825139,4087823⟩,
  ⟨3825058,4087747⟩,
  ⟨3824977,4087671⟩,
  ⟨3824896,4087595⟩,
  ⟨3824815,4087519⟩,
  ⟨3824734,4087443⟩,
  ⟨3824653,4087367⟩,
  ⟨3824572,4087290⟩,
  ⟨3824492,4087214⟩,
  ⟨3824411,4087138⟩,
  ⟨3824330,4087062⟩,
  ⟨3824249,4086986⟩,
  ⟨3824168,4086910⟩,
  ⟨3824087,4086834⟩,
  ⟨3824007,4086758⟩,
  ⟨3823926,4086682⟩,
  ⟨3823845,4086606⟩,
  ⟨3823764,4086530⟩,
  ⟨3823684,4086454⟩,
  ⟨3823603,4086378⟩,
  ⟨3823522,4086302⟩
]

theorem screenA294200Block06080_06112 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06080 screenA294200Boundary06112 screenA294200Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6080 screenA294200Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows06112_06144 : List CellEndpoint := [
  ⟨3823442,4086226⟩,
  ⟨3823361,4086150⟩,
  ⟨3823280,4086074⟩,
  ⟨3823200,4085998⟩,
  ⟨3823119,4085922⟩,
  ⟨3823038,4085846⟩,
  ⟨3822958,4085770⟩,
  ⟨3822877,4085694⟩,
  ⟨3822796,4085619⟩,
  ⟨3822716,4085543⟩,
  ⟨3822635,4085467⟩,
  ⟨3822555,4085391⟩,
  ⟨3822474,4085315⟩,
  ⟨3822394,4085239⟩,
  ⟨3822313,4085164⟩,
  ⟨3822233,4085088⟩,
  ⟨3822152,4085012⟩,
  ⟨3822072,4084936⟩,
  ⟨3821991,4084860⟩,
  ⟨3821911,4084785⟩,
  ⟨3821830,4084709⟩,
  ⟨3821750,4084633⟩,
  ⟨3821669,4084557⟩,
  ⟨3821589,4084482⟩,
  ⟨3821508,4084406⟩,
  ⟨3821428,4084330⟩,
  ⟨3821348,4084255⟩,
  ⟨3821267,4084179⟩,
  ⟨3821187,4084103⟩,
  ⟨3821106,4084028⟩,
  ⟨3821026,4083952⟩,
  ⟨3820946,4083876⟩
]

theorem screenA294200Block06112_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06112 screenA294200Boundary06144 screenA294200Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 6112 screenA294200Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows05632_05696 : List CellEndpoint := screenA294200Rows05632_05664++screenA294200Rows05664_05696
theorem screenA294200Block05632_05696 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05632 screenA294200Boundary05696 screenA294200Rows05632_05696 :=
  screenA294200Block05632_05664.append screenA294200Block05664_05696

def screenA294200Rows05696_05760 : List CellEndpoint := screenA294200Rows05696_05728++screenA294200Rows05728_05760
theorem screenA294200Block05696_05760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05696 screenA294200Boundary05760 screenA294200Rows05696_05760 :=
  screenA294200Block05696_05728.append screenA294200Block05728_05760

def screenA294200Rows05632_05760 : List CellEndpoint := screenA294200Rows05632_05696++screenA294200Rows05696_05760
theorem screenA294200Block05632_05760 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05632 screenA294200Boundary05760 screenA294200Rows05632_05760 :=
  screenA294200Block05632_05696.append screenA294200Block05696_05760

def screenA294200Rows05760_05824 : List CellEndpoint := screenA294200Rows05760_05792++screenA294200Rows05792_05824
theorem screenA294200Block05760_05824 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05760 screenA294200Boundary05824 screenA294200Rows05760_05824 :=
  screenA294200Block05760_05792.append screenA294200Block05792_05824

def screenA294200Rows05824_05888 : List CellEndpoint := screenA294200Rows05824_05856++screenA294200Rows05856_05888
theorem screenA294200Block05824_05888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05824 screenA294200Boundary05888 screenA294200Rows05824_05888 :=
  screenA294200Block05824_05856.append screenA294200Block05856_05888

def screenA294200Rows05760_05888 : List CellEndpoint := screenA294200Rows05760_05824++screenA294200Rows05824_05888
theorem screenA294200Block05760_05888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05760 screenA294200Boundary05888 screenA294200Rows05760_05888 :=
  screenA294200Block05760_05824.append screenA294200Block05824_05888

def screenA294200Rows05632_05888 : List CellEndpoint := screenA294200Rows05632_05760++screenA294200Rows05760_05888
theorem screenA294200Block05632_05888 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05632 screenA294200Boundary05888 screenA294200Rows05632_05888 :=
  screenA294200Block05632_05760.append screenA294200Block05760_05888

def screenA294200Rows05888_05952 : List CellEndpoint := screenA294200Rows05888_05920++screenA294200Rows05920_05952
theorem screenA294200Block05888_05952 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05888 screenA294200Boundary05952 screenA294200Rows05888_05952 :=
  screenA294200Block05888_05920.append screenA294200Block05920_05952

def screenA294200Rows05952_06016 : List CellEndpoint := screenA294200Rows05952_05984++screenA294200Rows05984_06016
theorem screenA294200Block05952_06016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05952 screenA294200Boundary06016 screenA294200Rows05952_06016 :=
  screenA294200Block05952_05984.append screenA294200Block05984_06016

def screenA294200Rows05888_06016 : List CellEndpoint := screenA294200Rows05888_05952++screenA294200Rows05952_06016
theorem screenA294200Block05888_06016 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05888 screenA294200Boundary06016 screenA294200Rows05888_06016 :=
  screenA294200Block05888_05952.append screenA294200Block05952_06016

def screenA294200Rows06016_06080 : List CellEndpoint := screenA294200Rows06016_06048++screenA294200Rows06048_06080
theorem screenA294200Block06016_06080 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06016 screenA294200Boundary06080 screenA294200Rows06016_06080 :=
  screenA294200Block06016_06048.append screenA294200Block06048_06080

def screenA294200Rows06080_06144 : List CellEndpoint := screenA294200Rows06080_06112++screenA294200Rows06112_06144
theorem screenA294200Block06080_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06080 screenA294200Boundary06144 screenA294200Rows06080_06144 :=
  screenA294200Block06080_06112.append screenA294200Block06112_06144

def screenA294200Rows06016_06144 : List CellEndpoint := screenA294200Rows06016_06080++screenA294200Rows06080_06144
theorem screenA294200Block06016_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary06016 screenA294200Boundary06144 screenA294200Rows06016_06144 :=
  screenA294200Block06016_06080.append screenA294200Block06080_06144

def screenA294200Rows05888_06144 : List CellEndpoint := screenA294200Rows05888_06016++screenA294200Rows06016_06144
theorem screenA294200Block05888_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05888 screenA294200Boundary06144 screenA294200Rows05888_06144 :=
  screenA294200Block05888_06016.append screenA294200Block06016_06144

def screenA294200Rows05632_06144 : List CellEndpoint := screenA294200Rows05632_05888++screenA294200Rows05888_06144
theorem screenA294200Block05632_06144 : GridCertificateBlock screenA294200Parameters screenA294200Boundary05632 screenA294200Boundary06144 screenA294200Rows05632_06144 :=
  screenA294200Block05632_05888.append screenA294200Block05888_06144

end V8.RealModel.ScreenGrid
