import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows08192_08224 : List CellEndpoint := [
  ⟨3859429,4120409⟩,
  ⟨3859369,4120352⟩,
  ⟨3859309,4120296⟩,
  ⟨3859249,4120240⟩,
  ⟨3859190,4120184⟩,
  ⟨3859130,4120128⟩,
  ⟨3859070,4120071⟩,
  ⟨3859010,4120015⟩,
  ⟨3858950,4119959⟩,
  ⟨3858890,4119903⟩,
  ⟨3858830,4119847⟩,
  ⟨3858770,4119790⟩,
  ⟨3858710,4119734⟩,
  ⟨3858650,4119678⟩,
  ⟨3858591,4119622⟩,
  ⟨3858531,4119566⟩,
  ⟨3858471,4119510⟩,
  ⟨3858411,4119453⟩,
  ⟨3858351,4119397⟩,
  ⟨3858291,4119341⟩,
  ⟨3858231,4119285⟩,
  ⟨3858172,4119229⟩,
  ⟨3858112,4119173⟩,
  ⟨3858052,4119117⟩,
  ⟨3857992,4119061⟩,
  ⟨3857932,4119004⟩,
  ⟨3857872,4118948⟩,
  ⟨3857813,4118892⟩,
  ⟨3857753,4118836⟩,
  ⟨3857693,4118780⟩,
  ⟨3857633,4118724⟩,
  ⟨3857574,4118668⟩
]

theorem screenB585100Block08192_08224 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary08224 screenB585100Rows08192_08224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8192 screenB585100Rows08192_08224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08224_08256 : List CellEndpoint := [
  ⟨3857514,4118612⟩,
  ⟨3857454,4118556⟩,
  ⟨3857394,4118500⟩,
  ⟨3857335,4118444⟩,
  ⟨3857275,4118388⟩,
  ⟨3857215,4118332⟩,
  ⟨3857155,4118276⟩,
  ⟨3857096,4118220⟩,
  ⟨3857036,4118164⟩,
  ⟨3856976,4118108⟩,
  ⟨3856916,4118052⟩,
  ⟨3856857,4117996⟩,
  ⟨3856797,4117940⟩,
  ⟨3856737,4117884⟩,
  ⟨3856678,4117828⟩,
  ⟨3856618,4117772⟩,
  ⟨3856558,4117716⟩,
  ⟨3856499,4117660⟩,
  ⟨3856439,4117604⟩,
  ⟨3856379,4117548⟩,
  ⟨3856320,4117492⟩,
  ⟨3856260,4117436⟩,
  ⟨3856201,4117380⟩,
  ⟨3856141,4117324⟩,
  ⟨3856081,4117269⟩,
  ⟨3856022,4117213⟩,
  ⟨3855962,4117157⟩,
  ⟨3855902,4117101⟩,
  ⟨3855843,4117045⟩,
  ⟨3855783,4116989⟩,
  ⟨3855724,4116933⟩,
  ⟨3855664,4116877⟩
]

theorem screenB585100Block08224_08256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08224 screenB585100Boundary08256 screenB585100Rows08224_08256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8224 screenB585100Rows08224_08256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08256_08288 : List CellEndpoint := [
  ⟨3855605,4116821⟩,
  ⟨3855545,4116766⟩,
  ⟨3855485,4116710⟩,
  ⟨3855426,4116654⟩,
  ⟨3855366,4116598⟩,
  ⟨3855307,4116542⟩,
  ⟨3855247,4116486⟩,
  ⟨3855188,4116431⟩,
  ⟨3855128,4116375⟩,
  ⟨3855069,4116319⟩,
  ⟨3855009,4116263⟩,
  ⟨3854950,4116207⟩,
  ⟨3854890,4116152⟩,
  ⟨3854831,4116096⟩,
  ⟨3854771,4116040⟩,
  ⟨3854712,4115984⟩,
  ⟨3854652,4115929⟩,
  ⟨3854593,4115873⟩,
  ⟨3854533,4115817⟩,
  ⟨3854474,4115761⟩,
  ⟨3854415,4115706⟩,
  ⟨3854355,4115650⟩,
  ⟨3854296,4115594⟩,
  ⟨3854236,4115538⟩,
  ⟨3854177,4115483⟩,
  ⟨3854117,4115427⟩,
  ⟨3854058,4115371⟩,
  ⟨3853999,4115316⟩,
  ⟨3853939,4115260⟩,
  ⟨3853880,4115204⟩,
  ⟨3853821,4115149⟩,
  ⟨3853761,4115093⟩
]

theorem screenB585100Block08256_08288 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08256 screenB585100Boundary08288 screenB585100Rows08256_08288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8256 screenB585100Rows08256_08288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08288_08320 : List CellEndpoint := [
  ⟨3853702,4115037⟩,
  ⟨3853642,4114982⟩,
  ⟨3853583,4114926⟩,
  ⟨3853524,4114870⟩,
  ⟨3853464,4114815⟩,
  ⟨3853405,4114759⟩,
  ⟨3853346,4114703⟩,
  ⟨3853286,4114648⟩,
  ⟨3853227,4114592⟩,
  ⟨3853168,4114537⟩,
  ⟨3853108,4114481⟩,
  ⟨3853049,4114425⟩,
  ⟨3852990,4114370⟩,
  ⟨3852931,4114314⟩,
  ⟨3852871,4114259⟩,
  ⟨3852812,4114203⟩,
  ⟨3852753,4114147⟩,
  ⟨3852694,4114092⟩,
  ⟨3852634,4114036⟩,
  ⟨3852575,4113981⟩,
  ⟨3852516,4113925⟩,
  ⟨3852457,4113870⟩,
  ⟨3852397,4113814⟩,
  ⟨3852338,4113759⟩,
  ⟨3852279,4113703⟩,
  ⟨3852220,4113648⟩,
  ⟨3852160,4113592⟩,
  ⟨3852101,4113537⟩,
  ⟨3852042,4113481⟩,
  ⟨3851983,4113426⟩,
  ⟨3851924,4113370⟩,
  ⟨3851865,4113315⟩
]

theorem screenB585100Block08288_08320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08288 screenB585100Boundary08320 screenB585100Rows08288_08320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8288 screenB585100Rows08288_08320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08320_08352 : List CellEndpoint := [
  ⟨3851805,4113259⟩,
  ⟨3851746,4113204⟩,
  ⟨3851687,4113148⟩,
  ⟨3851628,4113093⟩,
  ⟨3851569,4113037⟩,
  ⟨3851510,4112982⟩,
  ⟨3851450,4112926⟩,
  ⟨3851391,4112871⟩,
  ⟨3851332,4112816⟩,
  ⟨3851273,4112760⟩,
  ⟨3851214,4112705⟩,
  ⟨3851155,4112649⟩,
  ⟨3851096,4112594⟩,
  ⟨3851037,4112539⟩,
  ⟨3850978,4112483⟩,
  ⟨3850918,4112428⟩,
  ⟨3850859,4112372⟩,
  ⟨3850800,4112317⟩,
  ⟨3850741,4112262⟩,
  ⟨3850682,4112206⟩,
  ⟨3850623,4112151⟩,
  ⟨3850564,4112096⟩,
  ⟨3850505,4112040⟩,
  ⟨3850446,4111985⟩,
  ⟨3850387,4111930⟩,
  ⟨3850328,4111874⟩,
  ⟨3850269,4111819⟩,
  ⟨3850210,4111764⟩,
  ⟨3850151,4111708⟩,
  ⟨3850092,4111653⟩,
  ⟨3850033,4111598⟩,
  ⟨3849974,4111542⟩
]

theorem screenB585100Block08320_08352 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08320 screenB585100Boundary08352 screenB585100Rows08320_08352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8320 screenB585100Rows08320_08352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08352_08384 : List CellEndpoint := [
  ⟨3849915,4111487⟩,
  ⟨3849856,4111432⟩,
  ⟨3849797,4111377⟩,
  ⟨3849738,4111321⟩,
  ⟨3849679,4111266⟩,
  ⟨3849620,4111211⟩,
  ⟨3849561,4111156⟩,
  ⟨3849502,4111100⟩,
  ⟨3849443,4111045⟩,
  ⟨3849384,4110990⟩,
  ⟨3849325,4110935⟩,
  ⟨3849266,4110880⟩,
  ⟨3849208,4110824⟩,
  ⟨3849149,4110769⟩,
  ⟨3849090,4110714⟩,
  ⟨3849031,4110659⟩,
  ⟨3848972,4110604⟩,
  ⟨3848913,4110548⟩,
  ⟨3848854,4110493⟩,
  ⟨3848795,4110438⟩,
  ⟨3848736,4110383⟩,
  ⟨3848678,4110328⟩,
  ⟨3848619,4110273⟩,
  ⟨3848560,4110217⟩,
  ⟨3848501,4110162⟩,
  ⟨3848442,4110107⟩,
  ⟨3848383,4110052⟩,
  ⟨3848325,4109997⟩,
  ⟨3848266,4109942⟩,
  ⟨3848207,4109887⟩,
  ⟨3848148,4109832⟩,
  ⟨3848089,4109776⟩
]

theorem screenB585100Block08352_08384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08352 screenB585100Boundary08384 screenB585100Rows08352_08384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8352 screenB585100Rows08352_08384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08384_08416 : List CellEndpoint := [
  ⟨3848031,4109721⟩,
  ⟨3847972,4109666⟩,
  ⟨3847913,4109611⟩,
  ⟨3847854,4109556⟩,
  ⟨3847796,4109501⟩,
  ⟨3847737,4109446⟩,
  ⟨3847678,4109391⟩,
  ⟨3847619,4109336⟩,
  ⟨3847561,4109281⟩,
  ⟨3847502,4109226⟩,
  ⟨3847443,4109171⟩,
  ⟨3847384,4109116⟩,
  ⟨3847326,4109061⟩,
  ⟨3847267,4109006⟩,
  ⟨3847208,4108951⟩,
  ⟨3847150,4108896⟩,
  ⟨3847091,4108841⟩,
  ⟨3847032,4108786⟩,
  ⟨3846974,4108731⟩,
  ⟨3846915,4108676⟩,
  ⟨3846856,4108621⟩,
  ⟨3846798,4108566⟩,
  ⟨3846739,4108511⟩,
  ⟨3846680,4108456⟩,
  ⟨3846622,4108401⟩,
  ⟨3846563,4108346⟩,
  ⟨3846504,4108291⟩,
  ⟨3846446,4108236⟩,
  ⟨3846387,4108181⟩,
  ⟨3846329,4108126⟩,
  ⟨3846270,4108071⟩,
  ⟨3846211,4108016⟩
]

theorem screenB585100Block08384_08416 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08384 screenB585100Boundary08416 screenB585100Rows08384_08416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8384 screenB585100Rows08384_08416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08416_08448 : List CellEndpoint := [
  ⟨3846153,4107962⟩,
  ⟨3846094,4107907⟩,
  ⟨3846036,4107852⟩,
  ⟨3845977,4107797⟩,
  ⟨3845918,4107742⟩,
  ⟨3845860,4107687⟩,
  ⟨3845801,4107632⟩,
  ⟨3845743,4107577⟩,
  ⟨3845684,4107523⟩,
  ⟨3845626,4107468⟩,
  ⟨3845567,4107413⟩,
  ⟨3845509,4107358⟩,
  ⟨3845450,4107303⟩,
  ⟨3845392,4107248⟩,
  ⟨3845333,4107194⟩,
  ⟨3845275,4107139⟩,
  ⟨3845216,4107084⟩,
  ⟨3845158,4107029⟩,
  ⟨3845099,4106974⟩,
  ⟨3845041,4106919⟩,
  ⟨3844982,4106865⟩,
  ⟨3844924,4106810⟩,
  ⟨3844865,4106755⟩,
  ⟨3844807,4106700⟩,
  ⟨3844748,4106646⟩,
  ⟨3844690,4106591⟩,
  ⟨3844631,4106536⟩,
  ⟨3844573,4106481⟩,
  ⟨3844514,4106427⟩,
  ⟨3844456,4106372⟩,
  ⟨3844398,4106317⟩,
  ⟨3844339,4106262⟩
]

theorem screenB585100Block08416_08448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08416 screenB585100Boundary08448 screenB585100Rows08416_08448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8416 screenB585100Rows08416_08448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08448_08480 : List CellEndpoint := [
  ⟨3844281,4106208⟩,
  ⟨3844222,4106153⟩,
  ⟨3844164,4106098⟩,
  ⟨3844106,4106044⟩,
  ⟨3844047,4105989⟩,
  ⟨3843989,4105934⟩,
  ⟨3843930,4105880⟩,
  ⟨3843872,4105825⟩,
  ⟨3843814,4105770⟩,
  ⟨3843755,4105716⟩,
  ⟨3843697,4105661⟩,
  ⟨3843639,4105606⟩,
  ⟨3843580,4105552⟩,
  ⟨3843522,4105497⟩,
  ⟨3843464,4105442⟩,
  ⟨3843405,4105388⟩,
  ⟨3843347,4105333⟩,
  ⟨3843289,4105278⟩,
  ⟨3843230,4105224⟩,
  ⟨3843172,4105169⟩,
  ⟨3843114,4105115⟩,
  ⟨3843055,4105060⟩,
  ⟨3842997,4105005⟩,
  ⟨3842939,4104951⟩,
  ⟨3842881,4104896⟩,
  ⟨3842822,4104842⟩,
  ⟨3842764,4104787⟩,
  ⟨3842706,4104733⟩,
  ⟨3842648,4104678⟩,
  ⟨3842589,4104623⟩,
  ⟨3842531,4104569⟩,
  ⟨3842473,4104514⟩
]

theorem screenB585100Block08448_08480 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08448 screenB585100Boundary08480 screenB585100Rows08448_08480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8448 screenB585100Rows08448_08480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08480_08512 : List CellEndpoint := [
  ⟨3842415,4104460⟩,
  ⟨3842356,4104405⟩,
  ⟨3842298,4104351⟩,
  ⟨3842240,4104296⟩,
  ⟨3842182,4104242⟩,
  ⟨3842124,4104187⟩,
  ⟨3842065,4104133⟩,
  ⟨3842007,4104078⟩,
  ⟨3841949,4104024⟩,
  ⟨3841891,4103969⟩,
  ⟨3841833,4103915⟩,
  ⟨3841775,4103860⟩,
  ⟨3841716,4103806⟩,
  ⟨3841658,4103751⟩,
  ⟨3841600,4103697⟩,
  ⟨3841542,4103643⟩,
  ⟨3841484,4103588⟩,
  ⟨3841426,4103534⟩,
  ⟨3841368,4103479⟩,
  ⟨3841310,4103425⟩,
  ⟨3841251,4103370⟩,
  ⟨3841193,4103316⟩,
  ⟨3841135,4103262⟩,
  ⟨3841077,4103207⟩,
  ⟨3841019,4103153⟩,
  ⟨3840961,4103098⟩,
  ⟨3840903,4103044⟩,
  ⟨3840845,4102990⟩,
  ⟨3840787,4102935⟩,
  ⟨3840729,4102881⟩,
  ⟨3840671,4102827⟩,
  ⟨3840613,4102772⟩
]

theorem screenB585100Block08480_08512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08480 screenB585100Boundary08512 screenB585100Rows08480_08512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8480 screenB585100Rows08480_08512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08512_08544 : List CellEndpoint := [
  ⟨3840555,4102718⟩,
  ⟨3840497,4102664⟩,
  ⟨3840439,4102609⟩,
  ⟨3840381,4102555⟩,
  ⟨3840323,4102501⟩,
  ⟨3840265,4102446⟩,
  ⟨3840207,4102392⟩,
  ⟨3840149,4102338⟩,
  ⟨3840091,4102283⟩,
  ⟨3840033,4102229⟩,
  ⟨3839975,4102175⟩,
  ⟨3839917,4102120⟩,
  ⟨3839859,4102066⟩,
  ⟨3839801,4102012⟩,
  ⟨3839743,4101958⟩,
  ⟨3839685,4101903⟩,
  ⟨3839627,4101849⟩,
  ⟨3839569,4101795⟩,
  ⟨3839511,4101741⟩,
  ⟨3839453,4101686⟩,
  ⟨3839395,4101632⟩,
  ⟨3839337,4101578⟩,
  ⟨3839280,4101524⟩,
  ⟨3839222,4101470⟩,
  ⟨3839164,4101415⟩,
  ⟨3839106,4101361⟩,
  ⟨3839048,4101307⟩,
  ⟨3838990,4101253⟩,
  ⟨3838932,4101199⟩,
  ⟨3838874,4101144⟩,
  ⟨3838817,4101090⟩,
  ⟨3838759,4101036⟩
]

theorem screenB585100Block08512_08544 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08512 screenB585100Boundary08544 screenB585100Rows08512_08544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8512 screenB585100Rows08512_08544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08544_08576 : List CellEndpoint := [
  ⟨3838701,4100982⟩,
  ⟨3838643,4100928⟩,
  ⟨3838585,4100874⟩,
  ⟨3838527,4100819⟩,
  ⟨3838470,4100765⟩,
  ⟨3838412,4100711⟩,
  ⟨3838354,4100657⟩,
  ⟨3838296,4100603⟩,
  ⟨3838238,4100549⟩,
  ⟨3838181,4100495⟩,
  ⟨3838123,4100441⟩,
  ⟨3838065,4100386⟩,
  ⟨3838007,4100332⟩,
  ⟨3837949,4100278⟩,
  ⟨3837892,4100224⟩,
  ⟨3837834,4100170⟩,
  ⟨3837776,4100116⟩,
  ⟨3837718,4100062⟩,
  ⟨3837661,4100008⟩,
  ⟨3837603,4099954⟩,
  ⟨3837545,4099900⟩,
  ⟨3837487,4099846⟩,
  ⟨3837430,4099792⟩,
  ⟨3837372,4099738⟩,
  ⟨3837314,4099684⟩,
  ⟨3837256,4099630⟩,
  ⟨3837199,4099576⟩,
  ⟨3837141,4099522⟩,
  ⟨3837083,4099468⟩,
  ⟨3837026,4099414⟩,
  ⟨3836968,4099360⟩,
  ⟨3836910,4099306⟩
]

theorem screenB585100Block08544_08576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08544 screenB585100Boundary08576 screenB585100Rows08544_08576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8544 screenB585100Rows08544_08576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08576_08608 : List CellEndpoint := [
  ⟨3836853,4099252⟩,
  ⟨3836795,4099198⟩,
  ⟨3836737,4099144⟩,
  ⟨3836680,4099090⟩,
  ⟨3836622,4099036⟩,
  ⟨3836564,4098982⟩,
  ⟨3836507,4098928⟩,
  ⟨3836449,4098874⟩,
  ⟨3836391,4098820⟩,
  ⟨3836334,4098766⟩,
  ⟨3836276,4098712⟩,
  ⟨3836219,4098658⟩,
  ⟨3836161,4098604⟩,
  ⟨3836103,4098550⟩,
  ⟨3836046,4098496⟩,
  ⟨3835988,4098443⟩,
  ⟨3835931,4098389⟩,
  ⟨3835873,4098335⟩,
  ⟨3835815,4098281⟩,
  ⟨3835758,4098227⟩,
  ⟨3835700,4098173⟩,
  ⟨3835643,4098119⟩,
  ⟨3835585,4098065⟩,
  ⟨3835528,4098012⟩,
  ⟨3835470,4097958⟩,
  ⟨3835413,4097904⟩,
  ⟨3835355,4097850⟩,
  ⟨3835298,4097796⟩,
  ⟨3835240,4097742⟩,
  ⟨3835183,4097689⟩,
  ⟨3835125,4097635⟩,
  ⟨3835068,4097581⟩
]

theorem screenB585100Block08576_08608 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08576 screenB585100Boundary08608 screenB585100Rows08576_08608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8576 screenB585100Rows08576_08608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08608_08640 : List CellEndpoint := [
  ⟨3835010,4097527⟩,
  ⟨3834953,4097473⟩,
  ⟨3834895,4097420⟩,
  ⟨3834838,4097366⟩,
  ⟨3834780,4097312⟩,
  ⟨3834723,4097258⟩,
  ⟨3834665,4097204⟩,
  ⟨3834608,4097151⟩,
  ⟨3834550,4097097⟩,
  ⟨3834493,4097043⟩,
  ⟨3834436,4096989⟩,
  ⟨3834378,4096936⟩,
  ⟨3834321,4096882⟩,
  ⟨3834263,4096828⟩,
  ⟨3834206,4096774⟩,
  ⟨3834149,4096721⟩,
  ⟨3834091,4096667⟩,
  ⟨3834034,4096613⟩,
  ⟨3833976,4096560⟩,
  ⟨3833919,4096506⟩,
  ⟨3833862,4096452⟩,
  ⟨3833804,4096399⟩,
  ⟨3833747,4096345⟩,
  ⟨3833690,4096291⟩,
  ⟨3833632,4096238⟩,
  ⟨3833575,4096184⟩,
  ⟨3833518,4096130⟩,
  ⟨3833460,4096077⟩,
  ⟨3833403,4096023⟩,
  ⟨3833346,4095969⟩,
  ⟨3833288,4095916⟩,
  ⟨3833231,4095862⟩
]

theorem screenB585100Block08608_08640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08608 screenB585100Boundary08640 screenB585100Rows08608_08640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8608 screenB585100Rows08608_08640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08640_08672 : List CellEndpoint := [
  ⟨3833174,4095808⟩,
  ⟨3833116,4095755⟩,
  ⟨3833059,4095701⟩,
  ⟨3833002,4095648⟩,
  ⟨3832945,4095594⟩,
  ⟨3832887,4095540⟩,
  ⟨3832830,4095487⟩,
  ⟨3832773,4095433⟩,
  ⟨3832716,4095380⟩,
  ⟨3832658,4095326⟩,
  ⟨3832601,4095272⟩,
  ⟨3832544,4095219⟩,
  ⟨3832487,4095165⟩,
  ⟨3832429,4095112⟩,
  ⟨3832372,4095058⟩,
  ⟨3832315,4095005⟩,
  ⟨3832258,4094951⟩,
  ⟨3832201,4094898⟩,
  ⟨3832143,4094844⟩,
  ⟨3832086,4094791⟩,
  ⟨3832029,4094737⟩,
  ⟨3831972,4094684⟩,
  ⟨3831915,4094630⟩,
  ⟨3831857,4094577⟩,
  ⟨3831800,4094523⟩,
  ⟨3831743,4094470⟩,
  ⟨3831686,4094416⟩,
  ⟨3831629,4094363⟩,
  ⟨3831572,4094309⟩,
  ⟨3831515,4094256⟩,
  ⟨3831457,4094202⟩,
  ⟨3831400,4094149⟩
]

theorem screenB585100Block08640_08672 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08640 screenB585100Boundary08672 screenB585100Rows08640_08672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8640 screenB585100Rows08640_08672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08672_08704 : List CellEndpoint := [
  ⟨3831343,4094095⟩,
  ⟨3831286,4094042⟩,
  ⟨3831229,4093989⟩,
  ⟨3831172,4093935⟩,
  ⟨3831115,4093882⟩,
  ⟨3831058,4093828⟩,
  ⟨3831001,4093775⟩,
  ⟨3830943,4093721⟩,
  ⟨3830886,4093668⟩,
  ⟨3830829,4093615⟩,
  ⟨3830772,4093561⟩,
  ⟨3830715,4093508⟩,
  ⟨3830658,4093454⟩,
  ⟨3830601,4093401⟩,
  ⟨3830544,4093348⟩,
  ⟨3830487,4093294⟩,
  ⟨3830430,4093241⟩,
  ⟨3830373,4093188⟩,
  ⟨3830316,4093134⟩,
  ⟨3830259,4093081⟩,
  ⟨3830202,4093028⟩,
  ⟨3830145,4092974⟩,
  ⟨3830088,4092921⟩,
  ⟨3830031,4092868⟩,
  ⟨3829974,4092814⟩,
  ⟨3829917,4092761⟩,
  ⟨3829860,4092708⟩,
  ⟨3829803,4092654⟩,
  ⟨3829746,4092601⟩,
  ⟨3829689,4092548⟩,
  ⟨3829632,4092495⟩,
  ⟨3829575,4092441⟩
]

theorem screenB585100Block08672_08704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08672 screenB585100Boundary08704 screenB585100Rows08672_08704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8672 screenB585100Rows08672_08704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08704_08736 : List CellEndpoint := [
  ⟨3829518,4092388⟩,
  ⟨3829461,4092335⟩,
  ⟨3829404,4092282⟩,
  ⟨3829347,4092228⟩,
  ⟨3829290,4092175⟩,
  ⟨3829233,4092122⟩,
  ⟨3829176,4092069⟩,
  ⟨3829119,4092015⟩,
  ⟨3829063,4091962⟩,
  ⟨3829006,4091909⟩,
  ⟨3828949,4091856⟩,
  ⟨3828892,4091802⟩,
  ⟨3828835,4091749⟩,
  ⟨3828778,4091696⟩,
  ⟨3828721,4091643⟩,
  ⟨3828664,4091590⟩,
  ⟨3828607,4091536⟩,
  ⟨3828551,4091483⟩,
  ⟨3828494,4091430⟩,
  ⟨3828437,4091377⟩,
  ⟨3828380,4091324⟩,
  ⟨3828323,4091271⟩,
  ⟨3828266,4091218⟩,
  ⟨3828210,4091164⟩,
  ⟨3828153,4091111⟩,
  ⟨3828096,4091058⟩,
  ⟨3828039,4091005⟩,
  ⟨3827982,4090952⟩,
  ⟨3827926,4090899⟩,
  ⟨3827869,4090846⟩,
  ⟨3827812,4090793⟩,
  ⟨3827755,4090739⟩
]

theorem screenB585100Block08704_08736 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08704 screenB585100Boundary08736 screenB585100Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8704 screenB585100Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08736_08768 : List CellEndpoint := [
  ⟨3827698,4090686⟩,
  ⟨3827642,4090633⟩,
  ⟨3827585,4090580⟩,
  ⟨3827528,4090527⟩,
  ⟨3827471,4090474⟩,
  ⟨3827415,4090421⟩,
  ⟨3827358,4090368⟩,
  ⟨3827301,4090315⟩,
  ⟨3827245,4090262⟩,
  ⟨3827188,4090209⟩,
  ⟨3827131,4090156⟩,
  ⟨3827074,4090103⟩,
  ⟨3827018,4090050⟩,
  ⟨3826961,4089997⟩,
  ⟨3826904,4089944⟩,
  ⟨3826848,4089891⟩,
  ⟨3826791,4089838⟩,
  ⟨3826734,4089785⟩,
  ⟨3826678,4089732⟩,
  ⟨3826621,4089679⟩,
  ⟨3826564,4089626⟩,
  ⟨3826508,4089573⟩,
  ⟨3826451,4089520⟩,
  ⟨3826394,4089467⟩,
  ⟨3826338,4089414⟩,
  ⟨3826281,4089361⟩,
  ⟨3826224,4089308⟩,
  ⟨3826168,4089255⟩,
  ⟨3826111,4089202⟩,
  ⟨3826055,4089149⟩,
  ⟨3825998,4089096⟩,
  ⟨3825941,4089043⟩
]

theorem screenB585100Block08736_08768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08736 screenB585100Boundary08768 screenB585100Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8736 screenB585100Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08768_08800 : List CellEndpoint := [
  ⟨3825885,4088990⟩,
  ⟨3825828,4088937⟩,
  ⟨3825772,4088884⟩,
  ⟨3825715,4088831⟩,
  ⟨3825659,4088779⟩,
  ⟨3825602,4088726⟩,
  ⟨3825545,4088673⟩,
  ⟨3825489,4088620⟩,
  ⟨3825432,4088567⟩,
  ⟨3825376,4088514⟩,
  ⟨3825319,4088461⟩,
  ⟨3825263,4088408⟩,
  ⟨3825206,4088356⟩,
  ⟨3825150,4088303⟩,
  ⟨3825093,4088250⟩,
  ⟨3825037,4088197⟩,
  ⟨3824980,4088144⟩,
  ⟨3824924,4088091⟩,
  ⟨3824867,4088039⟩,
  ⟨3824811,4087986⟩,
  ⟨3824754,4087933⟩,
  ⟨3824698,4087880⟩,
  ⟨3824641,4087827⟩,
  ⟨3824585,4087774⟩,
  ⟨3824528,4087722⟩,
  ⟨3824472,4087669⟩,
  ⟨3824415,4087616⟩,
  ⟨3824359,4087563⟩,
  ⟨3824302,4087511⟩,
  ⟨3824246,4087458⟩,
  ⟨3824190,4087405⟩,
  ⟨3824133,4087352⟩
]

theorem screenB585100Block08768_08800 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08768 screenB585100Boundary08800 screenB585100Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8768 screenB585100Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08800_08832 : List CellEndpoint := [
  ⟨3824077,4087300⟩,
  ⟨3824020,4087247⟩,
  ⟨3823964,4087194⟩,
  ⟨3823907,4087141⟩,
  ⟨3823851,4087089⟩,
  ⟨3823795,4087036⟩,
  ⟨3823738,4086983⟩,
  ⟨3823682,4086930⟩,
  ⟨3823626,4086878⟩,
  ⟨3823569,4086825⟩,
  ⟨3823513,4086772⟩,
  ⟨3823456,4086720⟩,
  ⟨3823400,4086667⟩,
  ⟨3823344,4086614⟩,
  ⟨3823287,4086562⟩,
  ⟨3823231,4086509⟩,
  ⟨3823175,4086456⟩,
  ⟨3823118,4086404⟩,
  ⟨3823062,4086351⟩,
  ⟨3823006,4086298⟩,
  ⟨3822949,4086246⟩,
  ⟨3822893,4086193⟩,
  ⟨3822837,4086140⟩,
  ⟨3822780,4086088⟩,
  ⟨3822724,4086035⟩,
  ⟨3822668,4085983⟩,
  ⟨3822612,4085930⟩,
  ⟨3822555,4085877⟩,
  ⟨3822499,4085825⟩,
  ⟨3822443,4085772⟩,
  ⟨3822387,4085720⟩,
  ⟨3822330,4085667⟩
]

theorem screenB585100Block08800_08832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08800 screenB585100Boundary08832 screenB585100Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8800 screenB585100Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08832_08864 : List CellEndpoint := [
  ⟨3822274,4085614⟩,
  ⟨3822218,4085562⟩,
  ⟨3822162,4085509⟩,
  ⟨3822105,4085457⟩,
  ⟨3822049,4085404⟩,
  ⟨3821993,4085352⟩,
  ⟨3821937,4085299⟩,
  ⟨3821880,4085247⟩,
  ⟨3821824,4085194⟩,
  ⟨3821768,4085142⟩,
  ⟨3821712,4085089⟩,
  ⟨3821656,4085036⟩,
  ⟨3821599,4084984⟩,
  ⟨3821543,4084931⟩,
  ⟨3821487,4084879⟩,
  ⟨3821431,4084826⟩,
  ⟨3821375,4084774⟩,
  ⟨3821319,4084721⟩,
  ⟨3821262,4084669⟩,
  ⟨3821206,4084617⟩,
  ⟨3821150,4084564⟩,
  ⟨3821094,4084512⟩,
  ⟨3821038,4084459⟩,
  ⟨3820982,4084407⟩,
  ⟨3820926,4084354⟩,
  ⟨3820870,4084302⟩,
  ⟨3820813,4084249⟩,
  ⟨3820757,4084197⟩,
  ⟨3820701,4084145⟩,
  ⟨3820645,4084092⟩,
  ⟨3820589,4084040⟩,
  ⟨3820533,4083987⟩
]

theorem screenB585100Block08832_08864 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08832 screenB585100Boundary08864 screenB585100Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8832 screenB585100Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08864_08896 : List CellEndpoint := [
  ⟨3820477,4083935⟩,
  ⟨3820421,4083882⟩,
  ⟨3820365,4083830⟩,
  ⟨3820309,4083778⟩,
  ⟨3820253,4083725⟩,
  ⟨3820197,4083673⟩,
  ⟨3820141,4083621⟩,
  ⟨3820084,4083568⟩,
  ⟨3820028,4083516⟩,
  ⟨3819972,4083463⟩,
  ⟨3819916,4083411⟩,
  ⟨3819860,4083359⟩,
  ⟨3819804,4083306⟩,
  ⟨3819748,4083254⟩,
  ⟨3819692,4083202⟩,
  ⟨3819636,4083149⟩,
  ⟨3819580,4083097⟩,
  ⟨3819524,4083045⟩,
  ⟨3819468,4082992⟩,
  ⟨3819412,4082940⟩,
  ⟨3819356,4082888⟩,
  ⟨3819301,4082836⟩,
  ⟨3819245,4082783⟩,
  ⟨3819189,4082731⟩,
  ⟨3819133,4082679⟩,
  ⟨3819077,4082626⟩,
  ⟨3819021,4082574⟩,
  ⟨3818965,4082522⟩,
  ⟨3818909,4082470⟩,
  ⟨3818853,4082417⟩,
  ⟨3818797,4082365⟩,
  ⟨3818741,4082313⟩
]

theorem screenB585100Block08864_08896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08864 screenB585100Boundary08896 screenB585100Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8864 screenB585100Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08896_08928 : List CellEndpoint := [
  ⟨3818685,4082261⟩,
  ⟨3818629,4082208⟩,
  ⟨3818573,4082156⟩,
  ⟨3818518,4082104⟩,
  ⟨3818462,4082052⟩,
  ⟨3818406,4082000⟩,
  ⟨3818350,4081947⟩,
  ⟨3818294,4081895⟩,
  ⟨3818238,4081843⟩,
  ⟨3818182,4081791⟩,
  ⟨3818126,4081739⟩,
  ⟨3818071,4081686⟩,
  ⟨3818015,4081634⟩,
  ⟨3817959,4081582⟩,
  ⟨3817903,4081530⟩,
  ⟨3817847,4081478⟩,
  ⟨3817791,4081426⟩,
  ⟨3817736,4081373⟩,
  ⟨3817680,4081321⟩,
  ⟨3817624,4081269⟩,
  ⟨3817568,4081217⟩,
  ⟨3817512,4081165⟩,
  ⟨3817457,4081113⟩,
  ⟨3817401,4081061⟩,
  ⟨3817345,4081009⟩,
  ⟨3817289,4080956⟩,
  ⟨3817234,4080904⟩,
  ⟨3817178,4080852⟩,
  ⟨3817122,4080800⟩,
  ⟨3817066,4080748⟩,
  ⟨3817010,4080696⟩,
  ⟨3816955,4080644⟩
]

theorem screenB585100Block08896_08928 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08896 screenB585100Boundary08928 screenB585100Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8896 screenB585100Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08928_08960 : List CellEndpoint := [
  ⟨3816899,4080592⟩,
  ⟨3816843,4080540⟩,
  ⟨3816788,4080488⟩,
  ⟨3816732,4080436⟩,
  ⟨3816676,4080384⟩,
  ⟨3816620,4080332⟩,
  ⟨3816565,4080280⟩,
  ⟨3816509,4080228⟩,
  ⟨3816453,4080175⟩,
  ⟨3816398,4080123⟩,
  ⟨3816342,4080071⟩,
  ⟨3816286,4080019⟩,
  ⟨3816231,4079967⟩,
  ⟨3816175,4079915⟩,
  ⟨3816119,4079863⟩,
  ⟨3816064,4079811⟩,
  ⟨3816008,4079759⟩,
  ⟨3815952,4079707⟩,
  ⟨3815897,4079656⟩,
  ⟨3815841,4079604⟩,
  ⟨3815785,4079552⟩,
  ⟨3815730,4079500⟩,
  ⟨3815674,4079448⟩,
  ⟨3815618,4079396⟩,
  ⟨3815563,4079344⟩,
  ⟨3815507,4079292⟩,
  ⟨3815452,4079240⟩,
  ⟨3815396,4079188⟩,
  ⟨3815340,4079136⟩,
  ⟨3815285,4079084⟩,
  ⟨3815229,4079032⟩,
  ⟨3815174,4078980⟩
]

theorem screenB585100Block08928_08960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08928 screenB585100Boundary08960 screenB585100Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8928 screenB585100Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08960_08992 : List CellEndpoint := [
  ⟨3815118,4078928⟩,
  ⟨3815063,4078877⟩,
  ⟨3815007,4078825⟩,
  ⟨3814951,4078773⟩,
  ⟨3814896,4078721⟩,
  ⟨3814840,4078669⟩,
  ⟨3814785,4078617⟩,
  ⟨3814729,4078565⟩,
  ⟨3814674,4078513⟩,
  ⟨3814618,4078462⟩,
  ⟨3814563,4078410⟩,
  ⟨3814507,4078358⟩,
  ⟨3814452,4078306⟩,
  ⟨3814396,4078254⟩,
  ⟨3814341,4078202⟩,
  ⟨3814285,4078151⟩,
  ⟨3814230,4078099⟩,
  ⟨3814174,4078047⟩,
  ⟨3814119,4077995⟩,
  ⟨3814063,4077943⟩,
  ⟨3814008,4077891⟩,
  ⟨3813952,4077840⟩,
  ⟨3813897,4077788⟩,
  ⟨3813841,4077736⟩,
  ⟨3813786,4077684⟩,
  ⟨3813731,4077633⟩,
  ⟨3813675,4077581⟩,
  ⟨3813620,4077529⟩,
  ⟨3813564,4077477⟩,
  ⟨3813509,4077426⟩,
  ⟨3813453,4077374⟩,
  ⟨3813398,4077322⟩
]

theorem screenB585100Block08960_08992 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08960 screenB585100Boundary08992 screenB585100Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8960 screenB585100Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08992_09024 : List CellEndpoint := [
  ⟨3813343,4077270⟩,
  ⟨3813287,4077219⟩,
  ⟨3813232,4077167⟩,
  ⟨3813176,4077115⟩,
  ⟨3813121,4077063⟩,
  ⟨3813066,4077012⟩,
  ⟨3813010,4076960⟩,
  ⟨3812955,4076908⟩,
  ⟨3812900,4076857⟩,
  ⟨3812844,4076805⟩,
  ⟨3812789,4076753⟩,
  ⟨3812734,4076702⟩,
  ⟨3812678,4076650⟩,
  ⟨3812623,4076598⟩,
  ⟨3812568,4076547⟩,
  ⟨3812512,4076495⟩,
  ⟨3812457,4076443⟩,
  ⟨3812402,4076392⟩,
  ⟨3812346,4076340⟩,
  ⟨3812291,4076288⟩,
  ⟨3812236,4076237⟩,
  ⟨3812180,4076185⟩,
  ⟨3812125,4076133⟩,
  ⟨3812070,4076082⟩,
  ⟨3812014,4076030⟩,
  ⟨3811959,4075979⟩,
  ⟨3811904,4075927⟩,
  ⟨3811849,4075875⟩,
  ⟨3811793,4075824⟩,
  ⟨3811738,4075772⟩,
  ⟨3811683,4075721⟩,
  ⟨3811628,4075669⟩
]

theorem screenB585100Block08992_09024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08992 screenB585100Boundary09024 screenB585100Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8992 screenB585100Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09024_09056 : List CellEndpoint := [
  ⟨3811572,4075617⟩,
  ⟨3811517,4075566⟩,
  ⟨3811462,4075514⟩,
  ⟨3811407,4075463⟩,
  ⟨3811352,4075411⟩,
  ⟨3811296,4075360⟩,
  ⟨3811241,4075308⟩,
  ⟨3811186,4075257⟩,
  ⟨3811131,4075205⟩,
  ⟨3811075,4075154⟩,
  ⟨3811020,4075102⟩,
  ⟨3810965,4075050⟩,
  ⟨3810910,4074999⟩,
  ⟨3810855,4074947⟩,
  ⟨3810800,4074896⟩,
  ⟨3810744,4074844⟩,
  ⟨3810689,4074793⟩,
  ⟨3810634,4074742⟩,
  ⟨3810579,4074690⟩,
  ⟨3810524,4074639⟩,
  ⟨3810469,4074587⟩,
  ⟨3810414,4074536⟩,
  ⟨3810358,4074484⟩,
  ⟨3810303,4074433⟩,
  ⟨3810248,4074381⟩,
  ⟨3810193,4074330⟩,
  ⟨3810138,4074278⟩,
  ⟨3810083,4074227⟩,
  ⟨3810028,4074176⟩,
  ⟨3809973,4074124⟩,
  ⟨3809918,4074073⟩,
  ⟨3809863,4074021⟩
]

theorem screenB585100Block09024_09056 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09024 screenB585100Boundary09056 screenB585100Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9024 screenB585100Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09056_09088 : List CellEndpoint := [
  ⟨3809807,4073970⟩,
  ⟨3809752,4073918⟩,
  ⟨3809697,4073867⟩,
  ⟨3809642,4073816⟩,
  ⟨3809587,4073764⟩,
  ⟨3809532,4073713⟩,
  ⟨3809477,4073662⟩,
  ⟨3809422,4073610⟩,
  ⟨3809367,4073559⟩,
  ⟨3809312,4073507⟩,
  ⟨3809257,4073456⟩,
  ⟨3809202,4073405⟩,
  ⟨3809147,4073353⟩,
  ⟨3809092,4073302⟩,
  ⟨3809037,4073251⟩,
  ⟨3808982,4073199⟩,
  ⟨3808927,4073148⟩,
  ⟨3808872,4073097⟩,
  ⟨3808817,4073045⟩,
  ⟨3808762,4072994⟩,
  ⟨3808707,4072943⟩,
  ⟨3808652,4072891⟩,
  ⟨3808597,4072840⟩,
  ⟨3808542,4072789⟩,
  ⟨3808487,4072738⟩,
  ⟨3808432,4072686⟩,
  ⟨3808377,4072635⟩,
  ⟨3808322,4072584⟩,
  ⟨3808267,4072532⟩,
  ⟨3808212,4072481⟩,
  ⟨3808158,4072430⟩,
  ⟨3808103,4072379⟩
]

theorem screenB585100Block09056_09088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09056 screenB585100Boundary09088 screenB585100Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9056 screenB585100Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09088_09120 : List CellEndpoint := [
  ⟨3808048,4072327⟩,
  ⟨3807993,4072276⟩,
  ⟨3807938,4072225⟩,
  ⟨3807883,4072174⟩,
  ⟨3807828,4072123⟩,
  ⟨3807773,4072071⟩,
  ⟨3807718,4072020⟩,
  ⟨3807664,4071969⟩,
  ⟨3807609,4071918⟩,
  ⟨3807554,4071866⟩,
  ⟨3807499,4071815⟩,
  ⟨3807444,4071764⟩,
  ⟨3807389,4071713⟩,
  ⟨3807334,4071662⟩,
  ⟨3807280,4071611⟩,
  ⟨3807225,4071559⟩,
  ⟨3807170,4071508⟩,
  ⟨3807115,4071457⟩,
  ⟨3807060,4071406⟩,
  ⟨3807005,4071355⟩,
  ⟨3806951,4071304⟩,
  ⟨3806896,4071252⟩,
  ⟨3806841,4071201⟩,
  ⟨3806786,4071150⟩,
  ⟨3806731,4071099⟩,
  ⟨3806677,4071048⟩,
  ⟨3806622,4070997⟩,
  ⟨3806567,4070946⟩,
  ⟨3806512,4070895⟩,
  ⟨3806457,4070844⟩,
  ⟨3806403,4070792⟩,
  ⟨3806348,4070741⟩
]

theorem screenB585100Block09088_09120 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09088 screenB585100Boundary09120 screenB585100Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9088 screenB585100Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09120_09152 : List CellEndpoint := [
  ⟨3806293,4070690⟩,
  ⟨3806238,4070639⟩,
  ⟨3806184,4070588⟩,
  ⟨3806129,4070537⟩,
  ⟨3806074,4070486⟩,
  ⟨3806020,4070435⟩,
  ⟨3805965,4070384⟩,
  ⟨3805910,4070333⟩,
  ⟨3805855,4070282⟩,
  ⟨3805801,4070231⟩,
  ⟨3805746,4070180⟩,
  ⟨3805691,4070129⟩,
  ⟨3805637,4070078⟩,
  ⟨3805582,4070027⟩,
  ⟨3805527,4069976⟩,
  ⟨3805473,4069925⟩,
  ⟨3805418,4069874⟩,
  ⟨3805363,4069823⟩,
  ⟨3805309,4069772⟩,
  ⟨3805254,4069721⟩,
  ⟨3805199,4069670⟩,
  ⟨3805145,4069619⟩,
  ⟨3805090,4069568⟩,
  ⟨3805035,4069517⟩,
  ⟨3804981,4069466⟩,
  ⟨3804926,4069415⟩,
  ⟨3804871,4069364⟩,
  ⟨3804817,4069313⟩,
  ⟨3804762,4069262⟩,
  ⟨3804708,4069211⟩,
  ⟨3804653,4069160⟩,
  ⟨3804598,4069109⟩
]

theorem screenB585100Block09120_09152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09120 screenB585100Boundary09152 screenB585100Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9120 screenB585100Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09152_09184 : List CellEndpoint := [
  ⟨3804544,4069058⟩,
  ⟨3804489,4069007⟩,
  ⟨3804435,4068956⟩,
  ⟨3804380,4068905⟩,
  ⟨3804325,4068855⟩,
  ⟨3804271,4068804⟩,
  ⟨3804216,4068753⟩,
  ⟨3804162,4068702⟩,
  ⟨3804107,4068651⟩,
  ⟨3804053,4068600⟩,
  ⟨3803998,4068549⟩,
  ⟨3803944,4068498⟩,
  ⟨3803889,4068447⟩,
  ⟨3803835,4068397⟩,
  ⟨3803780,4068346⟩,
  ⟨3803726,4068295⟩,
  ⟨3803671,4068244⟩,
  ⟨3803616,4068193⟩,
  ⟨3803562,4068142⟩,
  ⟨3803507,4068092⟩,
  ⟨3803453,4068041⟩,
  ⟨3803399,4067990⟩,
  ⟨3803344,4067939⟩,
  ⟨3803290,4067888⟩,
  ⟨3803235,4067837⟩,
  ⟨3803181,4067787⟩,
  ⟨3803126,4067736⟩,
  ⟨3803072,4067685⟩,
  ⟨3803017,4067634⟩,
  ⟨3802963,4067584⟩,
  ⟨3802908,4067533⟩,
  ⟨3802854,4067482⟩
]

theorem screenB585100Block09152_09184 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09152 screenB585100Boundary09184 screenB585100Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9152 screenB585100Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows09184_09216 : List CellEndpoint := [
  ⟨3802800,4067431⟩,
  ⟨3802745,4067380⟩,
  ⟨3802691,4067330⟩,
  ⟨3802636,4067279⟩,
  ⟨3802582,4067228⟩,
  ⟨3802527,4067177⟩,
  ⟨3802473,4067127⟩,
  ⟨3802419,4067076⟩,
  ⟨3802364,4067025⟩,
  ⟨3802310,4066975⟩,
  ⟨3802256,4066924⟩,
  ⟨3802201,4066873⟩,
  ⟨3802147,4066822⟩,
  ⟨3802092,4066772⟩,
  ⟨3802038,4066721⟩,
  ⟨3801984,4066670⟩,
  ⟨3801929,4066620⟩,
  ⟨3801875,4066569⟩,
  ⟨3801821,4066518⟩,
  ⟨3801766,4066468⟩,
  ⟨3801712,4066417⟩,
  ⟨3801658,4066366⟩,
  ⟨3801603,4066316⟩,
  ⟨3801549,4066265⟩,
  ⟨3801495,4066214⟩,
  ⟨3801440,4066164⟩,
  ⟨3801386,4066113⟩,
  ⟨3801332,4066062⟩,
  ⟨3801278,4066012⟩,
  ⟨3801223,4065961⟩,
  ⟨3801169,4065911⟩,
  ⟨3801115,4065860⟩
]

theorem screenB585100Block09184_09216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09184 screenB585100Boundary09216 screenB585100Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 9184 screenB585100Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08192_08256 : List CellEndpoint := screenB585100Rows08192_08224++screenB585100Rows08224_08256
theorem screenB585100Block08192_08256 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary08256 screenB585100Rows08192_08256 :=
  screenB585100Block08192_08224.append screenB585100Block08224_08256

def screenB585100Rows08256_08320 : List CellEndpoint := screenB585100Rows08256_08288++screenB585100Rows08288_08320
theorem screenB585100Block08256_08320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08256 screenB585100Boundary08320 screenB585100Rows08256_08320 :=
  screenB585100Block08256_08288.append screenB585100Block08288_08320

def screenB585100Rows08192_08320 : List CellEndpoint := screenB585100Rows08192_08256++screenB585100Rows08256_08320
theorem screenB585100Block08192_08320 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary08320 screenB585100Rows08192_08320 :=
  screenB585100Block08192_08256.append screenB585100Block08256_08320

def screenB585100Rows08320_08384 : List CellEndpoint := screenB585100Rows08320_08352++screenB585100Rows08352_08384
theorem screenB585100Block08320_08384 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08320 screenB585100Boundary08384 screenB585100Rows08320_08384 :=
  screenB585100Block08320_08352.append screenB585100Block08352_08384

def screenB585100Rows08384_08448 : List CellEndpoint := screenB585100Rows08384_08416++screenB585100Rows08416_08448
theorem screenB585100Block08384_08448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08384 screenB585100Boundary08448 screenB585100Rows08384_08448 :=
  screenB585100Block08384_08416.append screenB585100Block08416_08448

def screenB585100Rows08320_08448 : List CellEndpoint := screenB585100Rows08320_08384++screenB585100Rows08384_08448
theorem screenB585100Block08320_08448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08320 screenB585100Boundary08448 screenB585100Rows08320_08448 :=
  screenB585100Block08320_08384.append screenB585100Block08384_08448

def screenB585100Rows08192_08448 : List CellEndpoint := screenB585100Rows08192_08320++screenB585100Rows08320_08448
theorem screenB585100Block08192_08448 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary08448 screenB585100Rows08192_08448 :=
  screenB585100Block08192_08320.append screenB585100Block08320_08448

def screenB585100Rows08448_08512 : List CellEndpoint := screenB585100Rows08448_08480++screenB585100Rows08480_08512
theorem screenB585100Block08448_08512 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08448 screenB585100Boundary08512 screenB585100Rows08448_08512 :=
  screenB585100Block08448_08480.append screenB585100Block08480_08512

def screenB585100Rows08512_08576 : List CellEndpoint := screenB585100Rows08512_08544++screenB585100Rows08544_08576
theorem screenB585100Block08512_08576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08512 screenB585100Boundary08576 screenB585100Rows08512_08576 :=
  screenB585100Block08512_08544.append screenB585100Block08544_08576

def screenB585100Rows08448_08576 : List CellEndpoint := screenB585100Rows08448_08512++screenB585100Rows08512_08576
theorem screenB585100Block08448_08576 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08448 screenB585100Boundary08576 screenB585100Rows08448_08576 :=
  screenB585100Block08448_08512.append screenB585100Block08512_08576

def screenB585100Rows08576_08640 : List CellEndpoint := screenB585100Rows08576_08608++screenB585100Rows08608_08640
theorem screenB585100Block08576_08640 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08576 screenB585100Boundary08640 screenB585100Rows08576_08640 :=
  screenB585100Block08576_08608.append screenB585100Block08608_08640

def screenB585100Rows08640_08704 : List CellEndpoint := screenB585100Rows08640_08672++screenB585100Rows08672_08704
theorem screenB585100Block08640_08704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08640 screenB585100Boundary08704 screenB585100Rows08640_08704 :=
  screenB585100Block08640_08672.append screenB585100Block08672_08704

def screenB585100Rows08576_08704 : List CellEndpoint := screenB585100Rows08576_08640++screenB585100Rows08640_08704
theorem screenB585100Block08576_08704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08576 screenB585100Boundary08704 screenB585100Rows08576_08704 :=
  screenB585100Block08576_08640.append screenB585100Block08640_08704

def screenB585100Rows08448_08704 : List CellEndpoint := screenB585100Rows08448_08576++screenB585100Rows08576_08704
theorem screenB585100Block08448_08704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08448 screenB585100Boundary08704 screenB585100Rows08448_08704 :=
  screenB585100Block08448_08576.append screenB585100Block08576_08704

def screenB585100Rows08192_08704 : List CellEndpoint := screenB585100Rows08192_08448++screenB585100Rows08448_08704
theorem screenB585100Block08192_08704 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary08704 screenB585100Rows08192_08704 :=
  screenB585100Block08192_08448.append screenB585100Block08448_08704

def screenB585100Rows08704_08768 : List CellEndpoint := screenB585100Rows08704_08736++screenB585100Rows08736_08768
theorem screenB585100Block08704_08768 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08704 screenB585100Boundary08768 screenB585100Rows08704_08768 :=
  screenB585100Block08704_08736.append screenB585100Block08736_08768

def screenB585100Rows08768_08832 : List CellEndpoint := screenB585100Rows08768_08800++screenB585100Rows08800_08832
theorem screenB585100Block08768_08832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08768 screenB585100Boundary08832 screenB585100Rows08768_08832 :=
  screenB585100Block08768_08800.append screenB585100Block08800_08832

def screenB585100Rows08704_08832 : List CellEndpoint := screenB585100Rows08704_08768++screenB585100Rows08768_08832
theorem screenB585100Block08704_08832 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08704 screenB585100Boundary08832 screenB585100Rows08704_08832 :=
  screenB585100Block08704_08768.append screenB585100Block08768_08832

def screenB585100Rows08832_08896 : List CellEndpoint := screenB585100Rows08832_08864++screenB585100Rows08864_08896
theorem screenB585100Block08832_08896 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08832 screenB585100Boundary08896 screenB585100Rows08832_08896 :=
  screenB585100Block08832_08864.append screenB585100Block08864_08896

def screenB585100Rows08896_08960 : List CellEndpoint := screenB585100Rows08896_08928++screenB585100Rows08928_08960
theorem screenB585100Block08896_08960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08896 screenB585100Boundary08960 screenB585100Rows08896_08960 :=
  screenB585100Block08896_08928.append screenB585100Block08928_08960

def screenB585100Rows08832_08960 : List CellEndpoint := screenB585100Rows08832_08896++screenB585100Rows08896_08960
theorem screenB585100Block08832_08960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08832 screenB585100Boundary08960 screenB585100Rows08832_08960 :=
  screenB585100Block08832_08896.append screenB585100Block08896_08960

def screenB585100Rows08704_08960 : List CellEndpoint := screenB585100Rows08704_08832++screenB585100Rows08832_08960
theorem screenB585100Block08704_08960 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08704 screenB585100Boundary08960 screenB585100Rows08704_08960 :=
  screenB585100Block08704_08832.append screenB585100Block08832_08960

def screenB585100Rows08960_09024 : List CellEndpoint := screenB585100Rows08960_08992++screenB585100Rows08992_09024
theorem screenB585100Block08960_09024 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08960 screenB585100Boundary09024 screenB585100Rows08960_09024 :=
  screenB585100Block08960_08992.append screenB585100Block08992_09024

def screenB585100Rows09024_09088 : List CellEndpoint := screenB585100Rows09024_09056++screenB585100Rows09056_09088
theorem screenB585100Block09024_09088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09024 screenB585100Boundary09088 screenB585100Rows09024_09088 :=
  screenB585100Block09024_09056.append screenB585100Block09056_09088

def screenB585100Rows08960_09088 : List CellEndpoint := screenB585100Rows08960_09024++screenB585100Rows09024_09088
theorem screenB585100Block08960_09088 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08960 screenB585100Boundary09088 screenB585100Rows08960_09088 :=
  screenB585100Block08960_09024.append screenB585100Block09024_09088

def screenB585100Rows09088_09152 : List CellEndpoint := screenB585100Rows09088_09120++screenB585100Rows09120_09152
theorem screenB585100Block09088_09152 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09088 screenB585100Boundary09152 screenB585100Rows09088_09152 :=
  screenB585100Block09088_09120.append screenB585100Block09120_09152

def screenB585100Rows09152_09216 : List CellEndpoint := screenB585100Rows09152_09184++screenB585100Rows09184_09216
theorem screenB585100Block09152_09216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09152 screenB585100Boundary09216 screenB585100Rows09152_09216 :=
  screenB585100Block09152_09184.append screenB585100Block09184_09216

def screenB585100Rows09088_09216 : List CellEndpoint := screenB585100Rows09088_09152++screenB585100Rows09152_09216
theorem screenB585100Block09088_09216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary09088 screenB585100Boundary09216 screenB585100Rows09088_09216 :=
  screenB585100Block09088_09152.append screenB585100Block09152_09216

def screenB585100Rows08960_09216 : List CellEndpoint := screenB585100Rows08960_09088++screenB585100Rows09088_09216
theorem screenB585100Block08960_09216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08960 screenB585100Boundary09216 screenB585100Rows08960_09216 :=
  screenB585100Block08960_09088.append screenB585100Block09088_09216

def screenB585100Rows08704_09216 : List CellEndpoint := screenB585100Rows08704_08960++screenB585100Rows08960_09216
theorem screenB585100Block08704_09216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08704 screenB585100Boundary09216 screenB585100Rows08704_09216 :=
  screenB585100Block08704_08960.append screenB585100Block08960_09216

def screenB585100Rows08192_09216 : List CellEndpoint := screenB585100Rows08192_08704++screenB585100Rows08704_09216
theorem screenB585100Block08192_09216 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08192 screenB585100Boundary09216 screenB585100Rows08192_09216 :=
  screenB585100Block08192_08704.append screenB585100Block08704_09216

end V8.RealModel.ScreenGrid
