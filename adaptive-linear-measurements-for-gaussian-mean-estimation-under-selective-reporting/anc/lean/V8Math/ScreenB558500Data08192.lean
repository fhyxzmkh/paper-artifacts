import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows08192_08224 : List CellEndpoint := [
  ⟨3847861,4109564⟩,
  ⟨3847801,4109507⟩,
  ⟨3847741,4109451⟩,
  ⟨3847680,4109394⟩,
  ⟨3847620,4109338⟩,
  ⟨3847560,4109282⟩,
  ⟨3847500,4109225⟩,
  ⟨3847440,4109169⟩,
  ⟨3847380,4109113⟩,
  ⟨3847320,4109056⟩,
  ⟨3847260,4109000⟩,
  ⟨3847200,4108944⟩,
  ⟨3847139,4108887⟩,
  ⟨3847079,4108831⟩,
  ⟨3847019,4108775⟩,
  ⟨3846959,4108719⟩,
  ⟨3846899,4108662⟩,
  ⟨3846839,4108606⟩,
  ⟨3846779,4108550⟩,
  ⟨3846719,4108493⟩,
  ⟨3846659,4108437⟩,
  ⟨3846599,4108381⟩,
  ⟨3846539,4108325⟩,
  ⟨3846479,4108268⟩,
  ⟨3846419,4108212⟩,
  ⟨3846359,4108156⟩,
  ⟨3846299,4108100⟩,
  ⟨3846239,4108044⟩,
  ⟨3846179,4107987⟩,
  ⟨3846119,4107931⟩,
  ⟨3846059,4107875⟩,
  ⟨3845999,4107819⟩
]

theorem screenB558500Block08192_08224 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary08224 screenB558500Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8192 screenB558500Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08224_08256 : List CellEndpoint := [
  ⟨3845939,4107763⟩,
  ⟨3845879,4107706⟩,
  ⟨3845819,4107650⟩,
  ⟨3845759,4107594⟩,
  ⟨3845699,4107538⟩,
  ⟨3845639,4107482⟩,
  ⟨3845579,4107426⟩,
  ⟨3845519,4107369⟩,
  ⟨3845460,4107313⟩,
  ⟨3845400,4107257⟩,
  ⟨3845340,4107201⟩,
  ⟨3845280,4107145⟩,
  ⟨3845220,4107089⟩,
  ⟨3845160,4107033⟩,
  ⟨3845100,4106977⟩,
  ⟨3845040,4106920⟩,
  ⟨3844980,4106864⟩,
  ⟨3844921,4106808⟩,
  ⟨3844861,4106752⟩,
  ⟨3844801,4106696⟩,
  ⟨3844741,4106640⟩,
  ⟨3844681,4106584⟩,
  ⟨3844621,4106528⟩,
  ⟨3844561,4106472⟩,
  ⟨3844502,4106416⟩,
  ⟨3844442,4106360⟩,
  ⟨3844382,4106304⟩,
  ⟨3844322,4106248⟩,
  ⟨3844262,4106192⟩,
  ⟨3844203,4106136⟩,
  ⟨3844143,4106080⟩,
  ⟨3844083,4106024⟩
]

theorem screenB558500Block08224_08256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08224 screenB558500Boundary08256 screenB558500Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8224 screenB558500Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08256_08288 : List CellEndpoint := [
  ⟨3844023,4105968⟩,
  ⟨3843963,4105912⟩,
  ⟨3843904,4105856⟩,
  ⟨3843844,4105800⟩,
  ⟨3843784,4105744⟩,
  ⟨3843724,4105688⟩,
  ⟨3843665,4105632⟩,
  ⟨3843605,4105576⟩,
  ⟨3843545,4105520⟩,
  ⟨3843485,4105464⟩,
  ⟨3843426,4105408⟩,
  ⟨3843366,4105352⟩,
  ⟨3843306,4105296⟩,
  ⟨3843247,4105240⟩,
  ⟨3843187,4105185⟩,
  ⟨3843127,4105129⟩,
  ⟨3843068,4105073⟩,
  ⟨3843008,4105017⟩,
  ⟨3842948,4104961⟩,
  ⟨3842889,4104905⟩,
  ⟨3842829,4104849⟩,
  ⟨3842769,4104793⟩,
  ⟨3842710,4104738⟩,
  ⟨3842650,4104682⟩,
  ⟨3842590,4104626⟩,
  ⟨3842531,4104570⟩,
  ⟨3842471,4104514⟩,
  ⟨3842412,4104458⟩,
  ⟨3842352,4104402⟩,
  ⟨3842292,4104347⟩,
  ⟨3842233,4104291⟩,
  ⟨3842173,4104235⟩
]

theorem screenB558500Block08256_08288 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08256 screenB558500Boundary08288 screenB558500Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8256 screenB558500Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08288_08320 : List CellEndpoint := [
  ⟨3842114,4104179⟩,
  ⟨3842054,4104123⟩,
  ⟨3841995,4104068⟩,
  ⟨3841935,4104012⟩,
  ⟨3841875,4103956⟩,
  ⟨3841816,4103900⟩,
  ⟨3841756,4103845⟩,
  ⟨3841697,4103789⟩,
  ⟨3841637,4103733⟩,
  ⟨3841578,4103677⟩,
  ⟨3841518,4103622⟩,
  ⟨3841459,4103566⟩,
  ⟨3841399,4103510⟩,
  ⟨3841340,4103454⟩,
  ⟨3841280,4103399⟩,
  ⟨3841221,4103343⟩,
  ⟨3841161,4103287⟩,
  ⟨3841102,4103232⟩,
  ⟨3841042,4103176⟩,
  ⟨3840983,4103120⟩,
  ⟨3840923,4103065⟩,
  ⟨3840864,4103009⟩,
  ⟨3840805,4102953⟩,
  ⟨3840745,4102898⟩,
  ⟨3840686,4102842⟩,
  ⟨3840626,4102786⟩,
  ⟨3840567,4102731⟩,
  ⟨3840508,4102675⟩,
  ⟨3840448,4102619⟩,
  ⟨3840389,4102564⟩,
  ⟨3840329,4102508⟩,
  ⟨3840270,4102453⟩
]

theorem screenB558500Block08288_08320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08288 screenB558500Boundary08320 screenB558500Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8288 screenB558500Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08320_08352 : List CellEndpoint := [
  ⟨3840211,4102397⟩,
  ⟨3840151,4102341⟩,
  ⟨3840092,4102286⟩,
  ⟨3840032,4102230⟩,
  ⟨3839973,4102175⟩,
  ⟨3839914,4102119⟩,
  ⟨3839854,4102063⟩,
  ⟨3839795,4102008⟩,
  ⟨3839736,4101952⟩,
  ⟨3839676,4101897⟩,
  ⟨3839617,4101841⟩,
  ⟨3839558,4101786⟩,
  ⟨3839499,4101730⟩,
  ⟨3839439,4101675⟩,
  ⟨3839380,4101619⟩,
  ⟨3839321,4101564⟩,
  ⟨3839261,4101508⟩,
  ⟨3839202,4101453⟩,
  ⟨3839143,4101397⟩,
  ⟨3839084,4101342⟩,
  ⟨3839024,4101286⟩,
  ⟨3838965,4101231⟩,
  ⟨3838906,4101175⟩,
  ⟨3838847,4101120⟩,
  ⟨3838787,4101064⟩,
  ⟨3838728,4101009⟩,
  ⟨3838669,4100953⟩,
  ⟨3838610,4100898⟩,
  ⟨3838551,4100842⟩,
  ⟨3838491,4100787⟩,
  ⟨3838432,4100732⟩,
  ⟨3838373,4100676⟩
]

theorem screenB558500Block08320_08352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08320 screenB558500Boundary08352 screenB558500Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8320 screenB558500Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08352_08384 : List CellEndpoint := [
  ⟨3838314,4100621⟩,
  ⟨3838255,4100565⟩,
  ⟨3838195,4100510⟩,
  ⟨3838136,4100455⟩,
  ⟨3838077,4100399⟩,
  ⟨3838018,4100344⟩,
  ⟨3837959,4100288⟩,
  ⟨3837900,4100233⟩,
  ⟨3837841,4100178⟩,
  ⟨3837781,4100122⟩,
  ⟨3837722,4100067⟩,
  ⟨3837663,4100012⟩,
  ⟨3837604,4099956⟩,
  ⟨3837545,4099901⟩,
  ⟨3837486,4099846⟩,
  ⟨3837427,4099790⟩,
  ⟨3837368,4099735⟩,
  ⟨3837308,4099680⟩,
  ⟨3837249,4099624⟩,
  ⟨3837190,4099569⟩,
  ⟨3837131,4099514⟩,
  ⟨3837072,4099458⟩,
  ⟨3837013,4099403⟩,
  ⟨3836954,4099348⟩,
  ⟨3836895,4099293⟩,
  ⟨3836836,4099237⟩,
  ⟨3836777,4099182⟩,
  ⟨3836718,4099127⟩,
  ⟨3836659,4099072⟩,
  ⟨3836600,4099016⟩,
  ⟨3836541,4098961⟩,
  ⟨3836482,4098906⟩
]

theorem screenB558500Block08352_08384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08352 screenB558500Boundary08384 screenB558500Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8352 screenB558500Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08384_08416 : List CellEndpoint := [
  ⟨3836423,4098851⟩,
  ⟨3836364,4098795⟩,
  ⟨3836305,4098740⟩,
  ⟨3836246,4098685⟩,
  ⟨3836187,4098630⟩,
  ⟨3836128,4098575⟩,
  ⟨3836069,4098519⟩,
  ⟨3836010,4098464⟩,
  ⟨3835951,4098409⟩,
  ⟨3835892,4098354⟩,
  ⟨3835833,4098299⟩,
  ⟨3835774,4098244⟩,
  ⟨3835715,4098188⟩,
  ⟨3835656,4098133⟩,
  ⟨3835597,4098078⟩,
  ⟨3835539,4098023⟩,
  ⟨3835480,4097968⟩,
  ⟨3835421,4097913⟩,
  ⟨3835362,4097858⟩,
  ⟨3835303,4097802⟩,
  ⟨3835244,4097747⟩,
  ⟨3835185,4097692⟩,
  ⟨3835126,4097637⟩,
  ⟨3835068,4097582⟩,
  ⟨3835009,4097527⟩,
  ⟨3834950,4097472⟩,
  ⟨3834891,4097417⟩,
  ⟨3834832,4097362⟩,
  ⟨3834773,4097307⟩,
  ⟨3834714,4097252⟩,
  ⟨3834656,4097197⟩,
  ⟨3834597,4097142⟩
]

theorem screenB558500Block08384_08416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08384 screenB558500Boundary08416 screenB558500Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8384 screenB558500Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08416_08448 : List CellEndpoint := [
  ⟨3834538,4097087⟩,
  ⟨3834479,4097032⟩,
  ⟨3834420,4096977⟩,
  ⟨3834362,4096922⟩,
  ⟨3834303,4096866⟩,
  ⟨3834244,4096811⟩,
  ⟨3834185,4096756⟩,
  ⟨3834127,4096701⟩,
  ⟨3834068,4096647⟩,
  ⟨3834009,4096592⟩,
  ⟨3833950,4096537⟩,
  ⟨3833892,4096482⟩,
  ⟨3833833,4096427⟩,
  ⟨3833774,4096372⟩,
  ⟨3833715,4096317⟩,
  ⟨3833657,4096262⟩,
  ⟨3833598,4096207⟩,
  ⟨3833539,4096152⟩,
  ⟨3833481,4096097⟩,
  ⟨3833422,4096042⟩,
  ⟨3833363,4095987⟩,
  ⟨3833305,4095932⟩,
  ⟨3833246,4095877⟩,
  ⟨3833187,4095822⟩,
  ⟨3833129,4095767⟩,
  ⟨3833070,4095713⟩,
  ⟨3833011,4095658⟩,
  ⟨3832953,4095603⟩,
  ⟨3832894,4095548⟩,
  ⟨3832835,4095493⟩,
  ⟨3832777,4095438⟩,
  ⟨3832718,4095383⟩
]

theorem screenB558500Block08416_08448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08416 screenB558500Boundary08448 screenB558500Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8416 screenB558500Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08448_08480 : List CellEndpoint := [
  ⟨3832660,4095329⟩,
  ⟨3832601,4095274⟩,
  ⟨3832542,4095219⟩,
  ⟨3832484,4095164⟩,
  ⟨3832425,4095109⟩,
  ⟨3832367,4095054⟩,
  ⟨3832308,4095000⟩,
  ⟨3832250,4094945⟩,
  ⟨3832191,4094890⟩,
  ⟨3832132,4094835⟩,
  ⟨3832074,4094780⟩,
  ⟨3832015,4094726⟩,
  ⟨3831957,4094671⟩,
  ⟨3831898,4094616⟩,
  ⟨3831840,4094561⟩,
  ⟨3831781,4094507⟩,
  ⟨3831723,4094452⟩,
  ⟨3831664,4094397⟩,
  ⟨3831606,4094342⟩,
  ⟨3831547,4094288⟩,
  ⟨3831489,4094233⟩,
  ⟨3831430,4094178⟩,
  ⟨3831372,4094123⟩,
  ⟨3831313,4094069⟩,
  ⟨3831255,4094014⟩,
  ⟨3831196,4093959⟩,
  ⟨3831138,4093905⟩,
  ⟨3831079,4093850⟩,
  ⟨3831021,4093795⟩,
  ⟨3830962,4093740⟩,
  ⟨3830904,4093686⟩,
  ⟨3830846,4093631⟩
]

theorem screenB558500Block08448_08480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08448 screenB558500Boundary08480 screenB558500Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8448 screenB558500Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08480_08512 : List CellEndpoint := [
  ⟨3830787,4093576⟩,
  ⟨3830729,4093522⟩,
  ⟨3830670,4093467⟩,
  ⟨3830612,4093413⟩,
  ⟨3830553,4093358⟩,
  ⟨3830495,4093303⟩,
  ⟨3830437,4093249⟩,
  ⟨3830378,4093194⟩,
  ⟨3830320,4093139⟩,
  ⟨3830261,4093085⟩,
  ⟨3830203,4093030⟩,
  ⟨3830145,4092976⟩,
  ⟨3830086,4092921⟩,
  ⟨3830028,4092866⟩,
  ⟨3829970,4092812⟩,
  ⟨3829911,4092757⟩,
  ⟨3829853,4092703⟩,
  ⟨3829795,4092648⟩,
  ⟨3829736,4092594⟩,
  ⟨3829678,4092539⟩,
  ⟨3829620,4092484⟩,
  ⟨3829561,4092430⟩,
  ⟨3829503,4092375⟩,
  ⟨3829445,4092321⟩,
  ⟨3829386,4092266⟩,
  ⟨3829328,4092212⟩,
  ⟨3829270,4092157⟩,
  ⟨3829212,4092103⟩,
  ⟨3829153,4092048⟩,
  ⟨3829095,4091994⟩,
  ⟨3829037,4091939⟩,
  ⟨3828979,4091885⟩
]

theorem screenB558500Block08480_08512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08480 screenB558500Boundary08512 screenB558500Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8480 screenB558500Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08512_08544 : List CellEndpoint := [
  ⟨3828920,4091830⟩,
  ⟨3828862,4091776⟩,
  ⟨3828804,4091721⟩,
  ⟨3828746,4091667⟩,
  ⟨3828687,4091612⟩,
  ⟨3828629,4091558⟩,
  ⟨3828571,4091504⟩,
  ⟨3828513,4091449⟩,
  ⟨3828455,4091395⟩,
  ⟨3828396,4091340⟩,
  ⟨3828338,4091286⟩,
  ⟨3828280,4091231⟩,
  ⟨3828222,4091177⟩,
  ⟨3828164,4091123⟩,
  ⟨3828105,4091068⟩,
  ⟨3828047,4091014⟩,
  ⟨3827989,4090959⟩,
  ⟨3827931,4090905⟩,
  ⟨3827873,4090851⟩,
  ⟨3827815,4090796⟩,
  ⟨3827757,4090742⟩,
  ⟨3827699,4090688⟩,
  ⟨3827640,4090633⟩,
  ⟨3827582,4090579⟩,
  ⟨3827524,4090525⟩,
  ⟨3827466,4090470⟩,
  ⟨3827408,4090416⟩,
  ⟨3827350,4090362⟩,
  ⟨3827292,4090307⟩,
  ⟨3827234,4090253⟩,
  ⟨3827176,4090199⟩,
  ⟨3827118,4090144⟩
]

theorem screenB558500Block08512_08544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08512 screenB558500Boundary08544 screenB558500Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8512 screenB558500Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08544_08576 : List CellEndpoint := [
  ⟨3827060,4090090⟩,
  ⟨3827002,4090036⟩,
  ⟨3826943,4089981⟩,
  ⟨3826885,4089927⟩,
  ⟨3826827,4089873⟩,
  ⟨3826769,4089819⟩,
  ⟨3826711,4089764⟩,
  ⟨3826653,4089710⟩,
  ⟨3826595,4089656⟩,
  ⟨3826537,4089602⟩,
  ⟨3826479,4089547⟩,
  ⟨3826421,4089493⟩,
  ⟨3826363,4089439⟩,
  ⟨3826305,4089385⟩,
  ⟨3826247,4089331⟩,
  ⟨3826189,4089276⟩,
  ⟨3826132,4089222⟩,
  ⟨3826074,4089168⟩,
  ⟨3826016,4089114⟩,
  ⟨3825958,4089060⟩,
  ⟨3825900,4089005⟩,
  ⟨3825842,4088951⟩,
  ⟨3825784,4088897⟩,
  ⟨3825726,4088843⟩,
  ⟨3825668,4088789⟩,
  ⟨3825610,4088735⟩,
  ⟨3825552,4088680⟩,
  ⟨3825494,4088626⟩,
  ⟨3825436,4088572⟩,
  ⟨3825379,4088518⟩,
  ⟨3825321,4088464⟩,
  ⟨3825263,4088410⟩
]

theorem screenB558500Block08544_08576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08544 screenB558500Boundary08576 screenB558500Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8544 screenB558500Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08576_08608 : List CellEndpoint := [
  ⟨3825205,4088356⟩,
  ⟨3825147,4088302⟩,
  ⟨3825089,4088247⟩,
  ⟨3825031,4088193⟩,
  ⟨3824973,4088139⟩,
  ⟨3824916,4088085⟩,
  ⟨3824858,4088031⟩,
  ⟨3824800,4087977⟩,
  ⟨3824742,4087923⟩,
  ⟨3824684,4087869⟩,
  ⟨3824627,4087815⟩,
  ⟨3824569,4087761⟩,
  ⟨3824511,4087707⟩,
  ⟨3824453,4087653⟩,
  ⟨3824395,4087599⟩,
  ⟨3824337,4087545⟩,
  ⟨3824280,4087491⟩,
  ⟨3824222,4087437⟩,
  ⟨3824164,4087383⟩,
  ⟨3824106,4087329⟩,
  ⟨3824049,4087275⟩,
  ⟨3823991,4087221⟩,
  ⟨3823933,4087167⟩,
  ⟨3823875,4087113⟩,
  ⟨3823818,4087059⟩,
  ⟨3823760,4087005⟩,
  ⟨3823702,4086951⟩,
  ⟨3823644,4086897⟩,
  ⟨3823587,4086843⟩,
  ⟨3823529,4086789⟩,
  ⟨3823471,4086735⟩,
  ⟨3823414,4086681⟩
]

theorem screenB558500Block08576_08608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08576 screenB558500Boundary08608 screenB558500Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8576 screenB558500Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08608_08640 : List CellEndpoint := [
  ⟨3823356,4086627⟩,
  ⟨3823298,4086573⟩,
  ⟨3823241,4086519⟩,
  ⟨3823183,4086465⟩,
  ⟨3823125,4086411⟩,
  ⟨3823068,4086357⟩,
  ⟨3823010,4086304⟩,
  ⟨3822952,4086250⟩,
  ⟨3822895,4086196⟩,
  ⟨3822837,4086142⟩,
  ⟨3822779,4086088⟩,
  ⟨3822722,4086034⟩,
  ⟨3822664,4085980⟩,
  ⟨3822606,4085926⟩,
  ⟨3822549,4085873⟩,
  ⟨3822491,4085819⟩,
  ⟨3822434,4085765⟩,
  ⟨3822376,4085711⟩,
  ⟨3822318,4085657⟩,
  ⟨3822261,4085603⟩,
  ⟨3822203,4085550⟩,
  ⟨3822146,4085496⟩,
  ⟨3822088,4085442⟩,
  ⟨3822031,4085388⟩,
  ⟨3821973,4085334⟩,
  ⟨3821915,4085281⟩,
  ⟨3821858,4085227⟩,
  ⟨3821800,4085173⟩,
  ⟨3821743,4085119⟩,
  ⟨3821685,4085065⟩,
  ⟨3821628,4085012⟩,
  ⟨3821570,4084958⟩
]

theorem screenB558500Block08608_08640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08608 screenB558500Boundary08640 screenB558500Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8608 screenB558500Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08640_08672 : List CellEndpoint := [
  ⟨3821513,4084904⟩,
  ⟨3821455,4084850⟩,
  ⟨3821398,4084797⟩,
  ⟨3821340,4084743⟩,
  ⟨3821283,4084689⟩,
  ⟨3821225,4084635⟩,
  ⟨3821168,4084582⟩,
  ⟨3821110,4084528⟩,
  ⟨3821053,4084474⟩,
  ⟨3820995,4084421⟩,
  ⟨3820938,4084367⟩,
  ⟨3820880,4084313⟩,
  ⟨3820823,4084260⟩,
  ⟨3820766,4084206⟩,
  ⟨3820708,4084152⟩,
  ⟨3820651,4084099⟩,
  ⟨3820593,4084045⟩,
  ⟨3820536,4083991⟩,
  ⟨3820478,4083938⟩,
  ⟨3820421,4083884⟩,
  ⟨3820364,4083830⟩,
  ⟨3820306,4083777⟩,
  ⟨3820249,4083723⟩,
  ⟨3820191,4083669⟩,
  ⟨3820134,4083616⟩,
  ⟨3820077,4083562⟩,
  ⟨3820019,4083509⟩,
  ⟨3819962,4083455⟩,
  ⟨3819905,4083401⟩,
  ⟨3819847,4083348⟩,
  ⟨3819790,4083294⟩,
  ⟨3819733,4083241⟩
]

theorem screenB558500Block08640_08672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08640 screenB558500Boundary08672 screenB558500Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8640 screenB558500Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08672_08704 : List CellEndpoint := [
  ⟨3819675,4083187⟩,
  ⟨3819618,4083133⟩,
  ⟨3819561,4083080⟩,
  ⟨3819503,4083026⟩,
  ⟨3819446,4082973⟩,
  ⟨3819389,4082919⟩,
  ⟨3819331,4082866⟩,
  ⟨3819274,4082812⟩,
  ⟨3819217,4082759⟩,
  ⟨3819160,4082705⟩,
  ⟨3819102,4082652⟩,
  ⟨3819045,4082598⟩,
  ⟨3818988,4082545⟩,
  ⟨3818930,4082491⟩,
  ⟨3818873,4082438⟩,
  ⟨3818816,4082384⟩,
  ⟨3818759,4082331⟩,
  ⟨3818701,4082277⟩,
  ⟨3818644,4082224⟩,
  ⟨3818587,4082170⟩,
  ⟨3818530,4082117⟩,
  ⟨3818473,4082063⟩,
  ⟨3818415,4082010⟩,
  ⟨3818358,4081956⟩,
  ⟨3818301,4081903⟩,
  ⟨3818244,4081849⟩,
  ⟨3818187,4081796⟩,
  ⟨3818129,4081743⟩,
  ⟨3818072,4081689⟩,
  ⟨3818015,4081636⟩,
  ⟨3817958,4081582⟩,
  ⟨3817901,4081529⟩
]

theorem screenB558500Block08672_08704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08672 screenB558500Boundary08704 screenB558500Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8672 screenB558500Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08704_08736 : List CellEndpoint := [
  ⟨3817844,4081475⟩,
  ⟨3817786,4081422⟩,
  ⟨3817729,4081369⟩,
  ⟨3817672,4081315⟩,
  ⟨3817615,4081262⟩,
  ⟨3817558,4081209⟩,
  ⟨3817501,4081155⟩,
  ⟨3817444,4081102⟩,
  ⟨3817386,4081049⟩,
  ⟨3817329,4080995⟩,
  ⟨3817272,4080942⟩,
  ⟨3817215,4080888⟩,
  ⟨3817158,4080835⟩,
  ⟨3817101,4080782⟩,
  ⟨3817044,4080728⟩,
  ⟨3816987,4080675⟩,
  ⟨3816930,4080622⟩,
  ⟨3816873,4080569⟩,
  ⟨3816816,4080515⟩,
  ⟨3816759,4080462⟩,
  ⟨3816702,4080409⟩,
  ⟨3816645,4080355⟩,
  ⟨3816588,4080302⟩,
  ⟨3816530,4080249⟩,
  ⟨3816473,4080196⟩,
  ⟨3816416,4080142⟩,
  ⟨3816359,4080089⟩,
  ⟨3816302,4080036⟩,
  ⟨3816245,4079983⟩,
  ⟨3816188,4079929⟩,
  ⟨3816131,4079876⟩,
  ⟨3816074,4079823⟩
]

theorem screenB558500Block08704_08736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08704 screenB558500Boundary08736 screenB558500Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8704 screenB558500Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08736_08768 : List CellEndpoint := [
  ⟨3816017,4079770⟩,
  ⟨3815961,4079716⟩,
  ⟨3815904,4079663⟩,
  ⟨3815847,4079610⟩,
  ⟨3815790,4079557⟩,
  ⟨3815733,4079504⟩,
  ⟨3815676,4079450⟩,
  ⟨3815619,4079397⟩,
  ⟨3815562,4079344⟩,
  ⟨3815505,4079291⟩,
  ⟨3815448,4079238⟩,
  ⟨3815391,4079185⟩,
  ⟨3815334,4079131⟩,
  ⟨3815277,4079078⟩,
  ⟨3815220,4079025⟩,
  ⟨3815163,4078972⟩,
  ⟨3815107,4078919⟩,
  ⟨3815050,4078866⟩,
  ⟨3814993,4078813⟩,
  ⟨3814936,4078759⟩,
  ⟨3814879,4078706⟩,
  ⟨3814822,4078653⟩,
  ⟨3814765,4078600⟩,
  ⟨3814708,4078547⟩,
  ⟨3814652,4078494⟩,
  ⟨3814595,4078441⟩,
  ⟨3814538,4078388⟩,
  ⟨3814481,4078335⟩,
  ⟨3814424,4078282⟩,
  ⟨3814367,4078229⟩,
  ⟨3814311,4078175⟩,
  ⟨3814254,4078122⟩
]

theorem screenB558500Block08736_08768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08736 screenB558500Boundary08768 screenB558500Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8736 screenB558500Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08768_08800 : List CellEndpoint := [
  ⟨3814197,4078069⟩,
  ⟨3814140,4078016⟩,
  ⟨3814083,4077963⟩,
  ⟨3814027,4077910⟩,
  ⟨3813970,4077857⟩,
  ⟨3813913,4077804⟩,
  ⟨3813856,4077751⟩,
  ⟨3813800,4077698⟩,
  ⟨3813743,4077645⟩,
  ⟨3813686,4077592⟩,
  ⟨3813629,4077539⟩,
  ⟨3813573,4077486⟩,
  ⟨3813516,4077433⟩,
  ⟨3813459,4077380⟩,
  ⟨3813402,4077327⟩,
  ⟨3813346,4077274⟩,
  ⟨3813289,4077221⟩,
  ⟨3813232,4077168⟩,
  ⟨3813176,4077115⟩,
  ⟨3813119,4077062⟩,
  ⟨3813062,4077010⟩,
  ⟨3813005,4076957⟩,
  ⟨3812949,4076904⟩,
  ⟨3812892,4076851⟩,
  ⟨3812835,4076798⟩,
  ⟨3812779,4076745⟩,
  ⟨3812722,4076692⟩,
  ⟨3812665,4076639⟩,
  ⟨3812609,4076586⟩,
  ⟨3812552,4076533⟩,
  ⟨3812495,4076480⟩,
  ⟨3812439,4076428⟩
]

theorem screenB558500Block08768_08800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08768 screenB558500Boundary08800 screenB558500Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8768 screenB558500Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08800_08832 : List CellEndpoint := [
  ⟨3812382,4076375⟩,
  ⟨3812326,4076322⟩,
  ⟨3812269,4076269⟩,
  ⟨3812212,4076216⟩,
  ⟨3812156,4076163⟩,
  ⟨3812099,4076110⟩,
  ⟨3812042,4076058⟩,
  ⟨3811986,4076005⟩,
  ⟨3811929,4075952⟩,
  ⟨3811873,4075899⟩,
  ⟨3811816,4075846⟩,
  ⟨3811760,4075793⟩,
  ⟨3811703,4075741⟩,
  ⟨3811646,4075688⟩,
  ⟨3811590,4075635⟩,
  ⟨3811533,4075582⟩,
  ⟨3811477,4075529⟩,
  ⟨3811420,4075477⟩,
  ⟨3811364,4075424⟩,
  ⟨3811307,4075371⟩,
  ⟨3811251,4075318⟩,
  ⟨3811194,4075266⟩,
  ⟨3811138,4075213⟩,
  ⟨3811081,4075160⟩,
  ⟨3811025,4075107⟩,
  ⟨3810968,4075055⟩,
  ⟨3810912,4075002⟩,
  ⟨3810855,4074949⟩,
  ⟨3810799,4074896⟩,
  ⟨3810742,4074844⟩,
  ⟨3810686,4074791⟩,
  ⟨3810629,4074738⟩
]

theorem screenB558500Block08800_08832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08800 screenB558500Boundary08832 screenB558500Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8800 screenB558500Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08832_08864 : List CellEndpoint := [
  ⟨3810573,4074686⟩,
  ⟨3810516,4074633⟩,
  ⟨3810460,4074580⟩,
  ⟨3810403,4074527⟩,
  ⟨3810347,4074475⟩,
  ⟨3810291,4074422⟩,
  ⟨3810234,4074369⟩,
  ⟨3810178,4074317⟩,
  ⟨3810121,4074264⟩,
  ⟨3810065,4074211⟩,
  ⟨3810009,4074159⟩,
  ⟨3809952,4074106⟩,
  ⟨3809896,4074053⟩,
  ⟨3809839,4074001⟩,
  ⟨3809783,4073948⟩,
  ⟨3809727,4073896⟩,
  ⟨3809670,4073843⟩,
  ⟨3809614,4073790⟩,
  ⟨3809557,4073738⟩,
  ⟨3809501,4073685⟩,
  ⟨3809445,4073633⟩,
  ⟨3809388,4073580⟩,
  ⟨3809332,4073527⟩,
  ⟨3809276,4073475⟩,
  ⟨3809219,4073422⟩,
  ⟨3809163,4073370⟩,
  ⟨3809107,4073317⟩,
  ⟨3809050,4073265⟩,
  ⟨3808994,4073212⟩,
  ⟨3808938,4073159⟩,
  ⟨3808882,4073107⟩,
  ⟨3808825,4073054⟩
]

theorem screenB558500Block08832_08864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08832 screenB558500Boundary08864 screenB558500Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8832 screenB558500Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08864_08896 : List CellEndpoint := [
  ⟨3808769,4073002⟩,
  ⟨3808713,4072949⟩,
  ⟨3808656,4072897⟩,
  ⟨3808600,4072844⟩,
  ⟨3808544,4072792⟩,
  ⟨3808488,4072739⟩,
  ⟨3808431,4072687⟩,
  ⟨3808375,4072634⟩,
  ⟨3808319,4072582⟩,
  ⟨3808263,4072529⟩,
  ⟨3808206,4072477⟩,
  ⟨3808150,4072424⟩,
  ⟨3808094,4072372⟩,
  ⟨3808038,4072319⟩,
  ⟨3807982,4072267⟩,
  ⟨3807925,4072214⟩,
  ⟨3807869,4072162⟩,
  ⟨3807813,4072110⟩,
  ⟨3807757,4072057⟩,
  ⟨3807701,4072005⟩,
  ⟨3807644,4071952⟩,
  ⟨3807588,4071900⟩,
  ⟨3807532,4071847⟩,
  ⟨3807476,4071795⟩,
  ⟨3807420,4071743⟩,
  ⟨3807364,4071690⟩,
  ⟨3807307,4071638⟩,
  ⟨3807251,4071585⟩,
  ⟨3807195,4071533⟩,
  ⟨3807139,4071481⟩,
  ⟨3807083,4071428⟩,
  ⟨3807027,4071376⟩
]

theorem screenB558500Block08864_08896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08864 screenB558500Boundary08896 screenB558500Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8864 screenB558500Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08896_08928 : List CellEndpoint := [
  ⟨3806971,4071324⟩,
  ⟨3806915,4071271⟩,
  ⟨3806858,4071219⟩,
  ⟨3806802,4071166⟩,
  ⟨3806746,4071114⟩,
  ⟨3806690,4071062⟩,
  ⟨3806634,4071009⟩,
  ⟨3806578,4070957⟩,
  ⟨3806522,4070905⟩,
  ⟨3806466,4070853⟩,
  ⟨3806410,4070800⟩,
  ⟨3806354,4070748⟩,
  ⟨3806298,4070696⟩,
  ⟨3806242,4070643⟩,
  ⟨3806186,4070591⟩,
  ⟨3806129,4070539⟩,
  ⟨3806073,4070486⟩,
  ⟨3806017,4070434⟩,
  ⟨3805961,4070382⟩,
  ⟨3805905,4070330⟩,
  ⟨3805849,4070277⟩,
  ⟨3805793,4070225⟩,
  ⟨3805737,4070173⟩,
  ⟨3805681,4070121⟩,
  ⟨3805625,4070068⟩,
  ⟨3805569,4070016⟩,
  ⟨3805513,4069964⟩,
  ⟨3805457,4069912⟩,
  ⟨3805401,4069859⟩,
  ⟨3805345,4069807⟩,
  ⟨3805290,4069755⟩,
  ⟨3805234,4069703⟩
]

theorem screenB558500Block08896_08928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08896 screenB558500Boundary08928 screenB558500Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8896 screenB558500Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08928_08960 : List CellEndpoint := [
  ⟨3805178,4069651⟩,
  ⟨3805122,4069598⟩,
  ⟨3805066,4069546⟩,
  ⟨3805010,4069494⟩,
  ⟨3804954,4069442⟩,
  ⟨3804898,4069390⟩,
  ⟨3804842,4069338⟩,
  ⟨3804786,4069285⟩,
  ⟨3804730,4069233⟩,
  ⟨3804674,4069181⟩,
  ⟨3804618,4069129⟩,
  ⟨3804563,4069077⟩,
  ⟨3804507,4069025⟩,
  ⟨3804451,4068973⟩,
  ⟨3804395,4068920⟩,
  ⟨3804339,4068868⟩,
  ⟨3804283,4068816⟩,
  ⟨3804227,4068764⟩,
  ⟨3804171,4068712⟩,
  ⟨3804116,4068660⟩,
  ⟨3804060,4068608⟩,
  ⟨3804004,4068556⟩,
  ⟨3803948,4068504⟩,
  ⟨3803892,4068452⟩,
  ⟨3803836,4068400⟩,
  ⟨3803781,4068347⟩,
  ⟨3803725,4068295⟩,
  ⟨3803669,4068243⟩,
  ⟨3803613,4068191⟩,
  ⟨3803557,4068139⟩,
  ⟨3803502,4068087⟩,
  ⟨3803446,4068035⟩
]

theorem screenB558500Block08928_08960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08928 screenB558500Boundary08960 screenB558500Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8928 screenB558500Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08960_08992 : List CellEndpoint := [
  ⟨3803390,4067983⟩,
  ⟨3803334,4067931⟩,
  ⟨3803278,4067879⟩,
  ⟨3803223,4067827⟩,
  ⟨3803167,4067775⟩,
  ⟨3803111,4067723⟩,
  ⟨3803055,4067671⟩,
  ⟨3803000,4067619⟩,
  ⟨3802944,4067567⟩,
  ⟨3802888,4067515⟩,
  ⟨3802832,4067463⟩,
  ⟨3802777,4067411⟩,
  ⟨3802721,4067359⟩,
  ⟨3802665,4067307⟩,
  ⟨3802610,4067255⟩,
  ⟨3802554,4067203⟩,
  ⟨3802498,4067151⟩,
  ⟨3802443,4067099⟩,
  ⟨3802387,4067048⟩,
  ⟨3802331,4066996⟩,
  ⟨3802276,4066944⟩,
  ⟨3802220,4066892⟩,
  ⟨3802164,4066840⟩,
  ⟨3802109,4066788⟩,
  ⟨3802053,4066736⟩,
  ⟨3801997,4066684⟩,
  ⟨3801942,4066632⟩,
  ⟨3801886,4066580⟩,
  ⟨3801830,4066528⟩,
  ⟨3801775,4066477⟩,
  ⟨3801719,4066425⟩,
  ⟨3801663,4066373⟩
]

theorem screenB558500Block08960_08992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08960 screenB558500Boundary08992 screenB558500Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8960 screenB558500Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08992_09024 : List CellEndpoint := [
  ⟨3801608,4066321⟩,
  ⟨3801552,4066269⟩,
  ⟨3801497,4066217⟩,
  ⟨3801441,4066165⟩,
  ⟨3801385,4066114⟩,
  ⟨3801330,4066062⟩,
  ⟨3801274,4066010⟩,
  ⟨3801219,4065958⟩,
  ⟨3801163,4065906⟩,
  ⟨3801108,4065854⟩,
  ⟨3801052,4065803⟩,
  ⟨3800996,4065751⟩,
  ⟨3800941,4065699⟩,
  ⟨3800885,4065647⟩,
  ⟨3800830,4065595⟩,
  ⟨3800774,4065544⟩,
  ⟨3800719,4065492⟩,
  ⟨3800663,4065440⟩,
  ⟨3800608,4065388⟩,
  ⟨3800552,4065337⟩,
  ⟨3800497,4065285⟩,
  ⟨3800441,4065233⟩,
  ⟨3800386,4065181⟩,
  ⟨3800330,4065130⟩,
  ⟨3800275,4065078⟩,
  ⟨3800219,4065026⟩,
  ⟨3800164,4064974⟩,
  ⟨3800108,4064923⟩,
  ⟨3800053,4064871⟩,
  ⟨3799997,4064819⟩,
  ⟨3799942,4064768⟩,
  ⟨3799886,4064716⟩
]

theorem screenB558500Block08992_09024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08992 screenB558500Boundary09024 screenB558500Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 8992 screenB558500Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09024_09056 : List CellEndpoint := [
  ⟨3799831,4064664⟩,
  ⟨3799775,4064612⟩,
  ⟨3799720,4064561⟩,
  ⟨3799665,4064509⟩,
  ⟨3799609,4064457⟩,
  ⟨3799554,4064406⟩,
  ⟨3799498,4064354⟩,
  ⟨3799443,4064302⟩,
  ⟨3799387,4064251⟩,
  ⟨3799332,4064199⟩,
  ⟨3799277,4064147⟩,
  ⟨3799221,4064096⟩,
  ⟨3799166,4064044⟩,
  ⟨3799110,4063993⟩,
  ⟨3799055,4063941⟩,
  ⟨3799000,4063889⟩,
  ⟨3798944,4063838⟩,
  ⟨3798889,4063786⟩,
  ⟨3798834,4063734⟩,
  ⟨3798778,4063683⟩,
  ⟨3798723,4063631⟩,
  ⟨3798668,4063580⟩,
  ⟨3798612,4063528⟩,
  ⟨3798557,4063477⟩,
  ⟨3798502,4063425⟩,
  ⟨3798446,4063373⟩,
  ⟨3798391,4063322⟩,
  ⟨3798336,4063270⟩,
  ⟨3798280,4063219⟩,
  ⟨3798225,4063167⟩,
  ⟨3798170,4063116⟩,
  ⟨3798114,4063064⟩
]

theorem screenB558500Block09024_09056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09024 screenB558500Boundary09056 screenB558500Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9024 screenB558500Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09056_09088 : List CellEndpoint := [
  ⟨3798059,4063013⟩,
  ⟨3798004,4062961⟩,
  ⟨3797949,4062909⟩,
  ⟨3797893,4062858⟩,
  ⟨3797838,4062806⟩,
  ⟨3797783,4062755⟩,
  ⟨3797728,4062703⟩,
  ⟨3797672,4062652⟩,
  ⟨3797617,4062600⟩,
  ⟨3797562,4062549⟩,
  ⟨3797507,4062497⟩,
  ⟨3797451,4062446⟩,
  ⟨3797396,4062395⟩,
  ⟨3797341,4062343⟩,
  ⟨3797286,4062292⟩,
  ⟨3797230,4062240⟩,
  ⟨3797175,4062189⟩,
  ⟨3797120,4062137⟩,
  ⟨3797065,4062086⟩,
  ⟨3797010,4062034⟩,
  ⟨3796954,4061983⟩,
  ⟨3796899,4061931⟩,
  ⟨3796844,4061880⟩,
  ⟨3796789,4061829⟩,
  ⟨3796734,4061777⟩,
  ⟨3796679,4061726⟩,
  ⟨3796623,4061674⟩,
  ⟨3796568,4061623⟩,
  ⟨3796513,4061572⟩,
  ⟨3796458,4061520⟩,
  ⟨3796403,4061469⟩,
  ⟨3796348,4061418⟩
]

theorem screenB558500Block09056_09088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09056 screenB558500Boundary09088 screenB558500Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9056 screenB558500Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09088_09120 : List CellEndpoint := [
  ⟨3796293,4061366⟩,
  ⟨3796238,4061315⟩,
  ⟨3796182,4061263⟩,
  ⟨3796127,4061212⟩,
  ⟨3796072,4061161⟩,
  ⟨3796017,4061109⟩,
  ⟨3795962,4061058⟩,
  ⟨3795907,4061007⟩,
  ⟨3795852,4060955⟩,
  ⟨3795797,4060904⟩,
  ⟨3795742,4060853⟩,
  ⟨3795687,4060801⟩,
  ⟨3795632,4060750⟩,
  ⟨3795577,4060699⟩,
  ⟨3795521,4060647⟩,
  ⟨3795466,4060596⟩,
  ⟨3795411,4060545⟩,
  ⟨3795356,4060494⟩,
  ⟨3795301,4060442⟩,
  ⟨3795246,4060391⟩,
  ⟨3795191,4060340⟩,
  ⟨3795136,4060289⟩,
  ⟨3795081,4060237⟩,
  ⟨3795026,4060186⟩,
  ⟨3794971,4060135⟩,
  ⟨3794916,4060083⟩,
  ⟨3794861,4060032⟩,
  ⟨3794806,4059981⟩,
  ⟨3794751,4059930⟩,
  ⟨3794696,4059879⟩,
  ⟨3794641,4059827⟩,
  ⟨3794586,4059776⟩
]

theorem screenB558500Block09088_09120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09088 screenB558500Boundary09120 screenB558500Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9088 screenB558500Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09120_09152 : List CellEndpoint := [
  ⟨3794531,4059725⟩,
  ⟨3794476,4059674⟩,
  ⟨3794421,4059623⟩,
  ⟨3794367,4059571⟩,
  ⟨3794312,4059520⟩,
  ⟨3794257,4059469⟩,
  ⟨3794202,4059418⟩,
  ⟨3794147,4059367⟩,
  ⟨3794092,4059315⟩,
  ⟨3794037,4059264⟩,
  ⟨3793982,4059213⟩,
  ⟨3793927,4059162⟩,
  ⟨3793872,4059111⟩,
  ⟨3793817,4059060⟩,
  ⟨3793762,4059009⟩,
  ⟨3793707,4058957⟩,
  ⟨3793653,4058906⟩,
  ⟨3793598,4058855⟩,
  ⟨3793543,4058804⟩,
  ⟨3793488,4058753⟩,
  ⟨3793433,4058702⟩,
  ⟨3793378,4058651⟩,
  ⟨3793323,4058600⟩,
  ⟨3793269,4058548⟩,
  ⟨3793214,4058497⟩,
  ⟨3793159,4058446⟩,
  ⟨3793104,4058395⟩,
  ⟨3793049,4058344⟩,
  ⟨3792994,4058293⟩,
  ⟨3792940,4058242⟩,
  ⟨3792885,4058191⟩,
  ⟨3792830,4058140⟩
]

theorem screenB558500Block09120_09152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09120 screenB558500Boundary09152 screenB558500Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9120 screenB558500Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09152_09184 : List CellEndpoint := [
  ⟨3792775,4058089⟩,
  ⟨3792720,4058038⟩,
  ⟨3792666,4057987⟩,
  ⟨3792611,4057936⟩,
  ⟨3792556,4057885⟩,
  ⟨3792501,4057834⟩,
  ⟨3792447,4057783⟩,
  ⟨3792392,4057732⟩,
  ⟨3792337,4057681⟩,
  ⟨3792282,4057630⟩,
  ⟨3792227,4057579⟩,
  ⟨3792173,4057528⟩,
  ⟨3792118,4057477⟩,
  ⟨3792063,4057426⟩,
  ⟨3792009,4057375⟩,
  ⟨3791954,4057324⟩,
  ⟨3791899,4057273⟩,
  ⟨3791844,4057222⟩,
  ⟨3791790,4057171⟩,
  ⟨3791735,4057120⟩,
  ⟨3791680,4057069⟩,
  ⟨3791626,4057018⟩,
  ⟨3791571,4056967⟩,
  ⟨3791516,4056916⟩,
  ⟨3791461,4056865⟩,
  ⟨3791407,4056814⟩,
  ⟨3791352,4056763⟩,
  ⟨3791297,4056712⟩,
  ⟨3791243,4056662⟩,
  ⟨3791188,4056611⟩,
  ⟨3791133,4056560⟩,
  ⟨3791079,4056509⟩
]

theorem screenB558500Block09152_09184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09152 screenB558500Boundary09184 screenB558500Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9152 screenB558500Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows09184_09216 : List CellEndpoint := [
  ⟨3791024,4056458⟩,
  ⟨3790970,4056407⟩,
  ⟨3790915,4056356⟩,
  ⟨3790860,4056305⟩,
  ⟨3790806,4056254⟩,
  ⟨3790751,4056204⟩,
  ⟨3790696,4056153⟩,
  ⟨3790642,4056102⟩,
  ⟨3790587,4056051⟩,
  ⟨3790533,4056000⟩,
  ⟨3790478,4055949⟩,
  ⟨3790423,4055898⟩,
  ⟨3790369,4055848⟩,
  ⟨3790314,4055797⟩,
  ⟨3790260,4055746⟩,
  ⟨3790205,4055695⟩,
  ⟨3790151,4055644⟩,
  ⟨3790096,4055594⟩,
  ⟨3790041,4055543⟩,
  ⟨3789987,4055492⟩,
  ⟨3789932,4055441⟩,
  ⟨3789878,4055390⟩,
  ⟨3789823,4055340⟩,
  ⟨3789769,4055289⟩,
  ⟨3789714,4055238⟩,
  ⟨3789660,4055187⟩,
  ⟨3789605,4055137⟩,
  ⟨3789551,4055086⟩,
  ⟨3789496,4055035⟩,
  ⟨3789442,4054984⟩,
  ⟨3789387,4054934⟩,
  ⟨3789333,4054883⟩
]

theorem screenB558500Block09184_09216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09184 screenB558500Boundary09216 screenB558500Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 9184 screenB558500Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows08192_08256 : List CellEndpoint := screenB558500Rows08192_08224++screenB558500Rows08224_08256
theorem screenB558500Block08192_08256 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary08256 screenB558500Rows08192_08256 :=
  screenB558500Block08192_08224.append screenB558500Block08224_08256

def screenB558500Rows08256_08320 : List CellEndpoint := screenB558500Rows08256_08288++screenB558500Rows08288_08320
theorem screenB558500Block08256_08320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08256 screenB558500Boundary08320 screenB558500Rows08256_08320 :=
  screenB558500Block08256_08288.append screenB558500Block08288_08320

def screenB558500Rows08192_08320 : List CellEndpoint := screenB558500Rows08192_08256++screenB558500Rows08256_08320
theorem screenB558500Block08192_08320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary08320 screenB558500Rows08192_08320 :=
  screenB558500Block08192_08256.append screenB558500Block08256_08320

def screenB558500Rows08320_08384 : List CellEndpoint := screenB558500Rows08320_08352++screenB558500Rows08352_08384
theorem screenB558500Block08320_08384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08320 screenB558500Boundary08384 screenB558500Rows08320_08384 :=
  screenB558500Block08320_08352.append screenB558500Block08352_08384

def screenB558500Rows08384_08448 : List CellEndpoint := screenB558500Rows08384_08416++screenB558500Rows08416_08448
theorem screenB558500Block08384_08448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08384 screenB558500Boundary08448 screenB558500Rows08384_08448 :=
  screenB558500Block08384_08416.append screenB558500Block08416_08448

def screenB558500Rows08320_08448 : List CellEndpoint := screenB558500Rows08320_08384++screenB558500Rows08384_08448
theorem screenB558500Block08320_08448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08320 screenB558500Boundary08448 screenB558500Rows08320_08448 :=
  screenB558500Block08320_08384.append screenB558500Block08384_08448

def screenB558500Rows08192_08448 : List CellEndpoint := screenB558500Rows08192_08320++screenB558500Rows08320_08448
theorem screenB558500Block08192_08448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary08448 screenB558500Rows08192_08448 :=
  screenB558500Block08192_08320.append screenB558500Block08320_08448

def screenB558500Rows08448_08512 : List CellEndpoint := screenB558500Rows08448_08480++screenB558500Rows08480_08512
theorem screenB558500Block08448_08512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08448 screenB558500Boundary08512 screenB558500Rows08448_08512 :=
  screenB558500Block08448_08480.append screenB558500Block08480_08512

def screenB558500Rows08512_08576 : List CellEndpoint := screenB558500Rows08512_08544++screenB558500Rows08544_08576
theorem screenB558500Block08512_08576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08512 screenB558500Boundary08576 screenB558500Rows08512_08576 :=
  screenB558500Block08512_08544.append screenB558500Block08544_08576

def screenB558500Rows08448_08576 : List CellEndpoint := screenB558500Rows08448_08512++screenB558500Rows08512_08576
theorem screenB558500Block08448_08576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08448 screenB558500Boundary08576 screenB558500Rows08448_08576 :=
  screenB558500Block08448_08512.append screenB558500Block08512_08576

def screenB558500Rows08576_08640 : List CellEndpoint := screenB558500Rows08576_08608++screenB558500Rows08608_08640
theorem screenB558500Block08576_08640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08576 screenB558500Boundary08640 screenB558500Rows08576_08640 :=
  screenB558500Block08576_08608.append screenB558500Block08608_08640

def screenB558500Rows08640_08704 : List CellEndpoint := screenB558500Rows08640_08672++screenB558500Rows08672_08704
theorem screenB558500Block08640_08704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08640 screenB558500Boundary08704 screenB558500Rows08640_08704 :=
  screenB558500Block08640_08672.append screenB558500Block08672_08704

def screenB558500Rows08576_08704 : List CellEndpoint := screenB558500Rows08576_08640++screenB558500Rows08640_08704
theorem screenB558500Block08576_08704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08576 screenB558500Boundary08704 screenB558500Rows08576_08704 :=
  screenB558500Block08576_08640.append screenB558500Block08640_08704

def screenB558500Rows08448_08704 : List CellEndpoint := screenB558500Rows08448_08576++screenB558500Rows08576_08704
theorem screenB558500Block08448_08704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08448 screenB558500Boundary08704 screenB558500Rows08448_08704 :=
  screenB558500Block08448_08576.append screenB558500Block08576_08704

def screenB558500Rows08192_08704 : List CellEndpoint := screenB558500Rows08192_08448++screenB558500Rows08448_08704
theorem screenB558500Block08192_08704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary08704 screenB558500Rows08192_08704 :=
  screenB558500Block08192_08448.append screenB558500Block08448_08704

def screenB558500Rows08704_08768 : List CellEndpoint := screenB558500Rows08704_08736++screenB558500Rows08736_08768
theorem screenB558500Block08704_08768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08704 screenB558500Boundary08768 screenB558500Rows08704_08768 :=
  screenB558500Block08704_08736.append screenB558500Block08736_08768

def screenB558500Rows08768_08832 : List CellEndpoint := screenB558500Rows08768_08800++screenB558500Rows08800_08832
theorem screenB558500Block08768_08832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08768 screenB558500Boundary08832 screenB558500Rows08768_08832 :=
  screenB558500Block08768_08800.append screenB558500Block08800_08832

def screenB558500Rows08704_08832 : List CellEndpoint := screenB558500Rows08704_08768++screenB558500Rows08768_08832
theorem screenB558500Block08704_08832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08704 screenB558500Boundary08832 screenB558500Rows08704_08832 :=
  screenB558500Block08704_08768.append screenB558500Block08768_08832

def screenB558500Rows08832_08896 : List CellEndpoint := screenB558500Rows08832_08864++screenB558500Rows08864_08896
theorem screenB558500Block08832_08896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08832 screenB558500Boundary08896 screenB558500Rows08832_08896 :=
  screenB558500Block08832_08864.append screenB558500Block08864_08896

def screenB558500Rows08896_08960 : List CellEndpoint := screenB558500Rows08896_08928++screenB558500Rows08928_08960
theorem screenB558500Block08896_08960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08896 screenB558500Boundary08960 screenB558500Rows08896_08960 :=
  screenB558500Block08896_08928.append screenB558500Block08928_08960

def screenB558500Rows08832_08960 : List CellEndpoint := screenB558500Rows08832_08896++screenB558500Rows08896_08960
theorem screenB558500Block08832_08960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08832 screenB558500Boundary08960 screenB558500Rows08832_08960 :=
  screenB558500Block08832_08896.append screenB558500Block08896_08960

def screenB558500Rows08704_08960 : List CellEndpoint := screenB558500Rows08704_08832++screenB558500Rows08832_08960
theorem screenB558500Block08704_08960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08704 screenB558500Boundary08960 screenB558500Rows08704_08960 :=
  screenB558500Block08704_08832.append screenB558500Block08832_08960

def screenB558500Rows08960_09024 : List CellEndpoint := screenB558500Rows08960_08992++screenB558500Rows08992_09024
theorem screenB558500Block08960_09024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08960 screenB558500Boundary09024 screenB558500Rows08960_09024 :=
  screenB558500Block08960_08992.append screenB558500Block08992_09024

def screenB558500Rows09024_09088 : List CellEndpoint := screenB558500Rows09024_09056++screenB558500Rows09056_09088
theorem screenB558500Block09024_09088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09024 screenB558500Boundary09088 screenB558500Rows09024_09088 :=
  screenB558500Block09024_09056.append screenB558500Block09056_09088

def screenB558500Rows08960_09088 : List CellEndpoint := screenB558500Rows08960_09024++screenB558500Rows09024_09088
theorem screenB558500Block08960_09088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08960 screenB558500Boundary09088 screenB558500Rows08960_09088 :=
  screenB558500Block08960_09024.append screenB558500Block09024_09088

def screenB558500Rows09088_09152 : List CellEndpoint := screenB558500Rows09088_09120++screenB558500Rows09120_09152
theorem screenB558500Block09088_09152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09088 screenB558500Boundary09152 screenB558500Rows09088_09152 :=
  screenB558500Block09088_09120.append screenB558500Block09120_09152

def screenB558500Rows09152_09216 : List CellEndpoint := screenB558500Rows09152_09184++screenB558500Rows09184_09216
theorem screenB558500Block09152_09216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09152 screenB558500Boundary09216 screenB558500Rows09152_09216 :=
  screenB558500Block09152_09184.append screenB558500Block09184_09216

def screenB558500Rows09088_09216 : List CellEndpoint := screenB558500Rows09088_09152++screenB558500Rows09152_09216
theorem screenB558500Block09088_09216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary09088 screenB558500Boundary09216 screenB558500Rows09088_09216 :=
  screenB558500Block09088_09152.append screenB558500Block09152_09216

def screenB558500Rows08960_09216 : List CellEndpoint := screenB558500Rows08960_09088++screenB558500Rows09088_09216
theorem screenB558500Block08960_09216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08960 screenB558500Boundary09216 screenB558500Rows08960_09216 :=
  screenB558500Block08960_09088.append screenB558500Block09088_09216

def screenB558500Rows08704_09216 : List CellEndpoint := screenB558500Rows08704_08960++screenB558500Rows08960_09216
theorem screenB558500Block08704_09216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08704 screenB558500Boundary09216 screenB558500Rows08704_09216 :=
  screenB558500Block08704_08960.append screenB558500Block08960_09216

def screenB558500Rows08192_09216 : List CellEndpoint := screenB558500Rows08192_08704++screenB558500Rows08704_09216
theorem screenB558500Block08192_09216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary08192 screenB558500Boundary09216 screenB558500Rows08192_09216 :=
  screenB558500Block08192_08704.append screenB558500Block08704_09216

end V8.RealModel.ScreenGrid
