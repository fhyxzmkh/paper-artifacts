import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows07168_07200 : List CellEndpoint := [
  ⟨3918294,4175754⟩,
  ⟨3918227,4175691⟩,
  ⟨3918160,4175627⟩,
  ⟨3918092,4175564⟩,
  ⟨3918025,4175500⟩,
  ⟨3917957,4175437⟩,
  ⟨3917890,4175373⟩,
  ⟨3917823,4175310⟩,
  ⟨3917755,4175246⟩,
  ⟨3917688,4175183⟩,
  ⟨3917621,4175119⟩,
  ⟨3917553,4175056⟩,
  ⟨3917486,4174993⟩,
  ⟨3917419,4174929⟩,
  ⟨3917351,4174866⟩,
  ⟨3917284,4174802⟩,
  ⟨3917217,4174739⟩,
  ⟨3917150,4174676⟩,
  ⟨3917082,4174612⟩,
  ⟨3917015,4174549⟩,
  ⟨3916948,4174485⟩,
  ⟨3916880,4174422⟩,
  ⟨3916813,4174359⟩,
  ⟨3916746,4174295⟩,
  ⟨3916679,4174232⟩,
  ⟨3916612,4174169⟩,
  ⟨3916544,4174106⟩,
  ⟨3916477,4174042⟩,
  ⟨3916410,4173979⟩,
  ⟨3916343,4173916⟩,
  ⟨3916276,4173852⟩,
  ⟨3916208,4173789⟩
]

theorem screenB570600Block07168_07200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07168 screenB570600Boundary07200 screenB570600Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7168 screenB570600Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07200_07232 : List CellEndpoint := [
  ⟨3916141,4173726⟩,
  ⟨3916074,4173663⟩,
  ⟨3916007,4173599⟩,
  ⟨3915940,4173536⟩,
  ⟨3915873,4173473⟩,
  ⟨3915806,4173410⟩,
  ⟨3915738,4173346⟩,
  ⟨3915671,4173283⟩,
  ⟨3915604,4173220⟩,
  ⟨3915537,4173157⟩,
  ⟨3915470,4173094⟩,
  ⟨3915403,4173031⟩,
  ⟨3915336,4172967⟩,
  ⟨3915269,4172904⟩,
  ⟨3915202,4172841⟩,
  ⟨3915135,4172778⟩,
  ⟨3915068,4172715⟩,
  ⟨3915001,4172652⟩,
  ⟨3914934,4172589⟩,
  ⟨3914867,4172525⟩,
  ⟨3914800,4172462⟩,
  ⟨3914733,4172399⟩,
  ⟨3914666,4172336⟩,
  ⟨3914599,4172273⟩,
  ⟨3914532,4172210⟩,
  ⟨3914465,4172147⟩,
  ⟨3914398,4172084⟩,
  ⟨3914331,4172021⟩,
  ⟨3914264,4171958⟩,
  ⟨3914197,4171895⟩,
  ⟨3914130,4171832⟩,
  ⟨3914063,4171769⟩
]

theorem screenB570600Block07200_07232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07200 screenB570600Boundary07232 screenB570600Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7200 screenB570600Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07232_07264 : List CellEndpoint := [
  ⟨3913997,4171706⟩,
  ⟨3913930,4171643⟩,
  ⟨3913863,4171580⟩,
  ⟨3913796,4171517⟩,
  ⟨3913729,4171454⟩,
  ⟨3913662,4171391⟩,
  ⟨3913595,4171328⟩,
  ⟨3913528,4171265⟩,
  ⟨3913462,4171202⟩,
  ⟨3913395,4171139⟩,
  ⟨3913328,4171076⟩,
  ⟨3913261,4171013⟩,
  ⟨3913194,4170950⟩,
  ⟨3913128,4170887⟩,
  ⟨3913061,4170825⟩,
  ⟨3912994,4170762⟩,
  ⟨3912927,4170699⟩,
  ⟨3912861,4170636⟩,
  ⟨3912794,4170573⟩,
  ⟨3912727,4170510⟩,
  ⟨3912660,4170447⟩,
  ⟨3912594,4170384⟩,
  ⟨3912527,4170322⟩,
  ⟨3912460,4170259⟩,
  ⟨3912393,4170196⟩,
  ⟨3912327,4170133⟩,
  ⟨3912260,4170070⟩,
  ⟨3912193,4170008⟩,
  ⟨3912127,4169945⟩,
  ⟨3912060,4169882⟩,
  ⟨3911993,4169819⟩,
  ⟨3911927,4169757⟩
]

theorem screenB570600Block07232_07264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07232 screenB570600Boundary07264 screenB570600Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7232 screenB570600Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07264_07296 : List CellEndpoint := [
  ⟨3911860,4169694⟩,
  ⟨3911793,4169631⟩,
  ⟨3911727,4169568⟩,
  ⟨3911660,4169506⟩,
  ⟨3911594,4169443⟩,
  ⟨3911527,4169380⟩,
  ⟨3911460,4169317⟩,
  ⟨3911394,4169255⟩,
  ⟨3911327,4169192⟩,
  ⟨3911261,4169129⟩,
  ⟨3911194,4169067⟩,
  ⟨3911128,4169004⟩,
  ⟨3911061,4168941⟩,
  ⟨3910994,4168879⟩,
  ⟨3910928,4168816⟩,
  ⟨3910861,4168753⟩,
  ⟨3910795,4168691⟩,
  ⟨3910728,4168628⟩,
  ⟨3910662,4168565⟩,
  ⟨3910595,4168503⟩,
  ⟨3910529,4168440⟩,
  ⟨3910462,4168378⟩,
  ⟨3910396,4168315⟩,
  ⟨3910330,4168253⟩,
  ⟨3910263,4168190⟩,
  ⟨3910197,4168127⟩,
  ⟨3910130,4168065⟩,
  ⟨3910064,4168002⟩,
  ⟨3909997,4167940⟩,
  ⟨3909931,4167877⟩,
  ⟨3909865,4167815⟩,
  ⟨3909798,4167752⟩
]

theorem screenB570600Block07264_07296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07264 screenB570600Boundary07296 screenB570600Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7264 screenB570600Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07296_07328 : List CellEndpoint := [
  ⟨3909732,4167690⟩,
  ⟨3909665,4167627⟩,
  ⟨3909599,4167565⟩,
  ⟨3909533,4167502⟩,
  ⟨3909466,4167440⟩,
  ⟨3909400,4167377⟩,
  ⟨3909334,4167315⟩,
  ⟨3909267,4167252⟩,
  ⟨3909201,4167190⟩,
  ⟨3909135,4167127⟩,
  ⟨3909068,4167065⟩,
  ⟨3909002,4167003⟩,
  ⟨3908936,4166940⟩,
  ⟨3908869,4166878⟩,
  ⟨3908803,4166815⟩,
  ⟨3908737,4166753⟩,
  ⟨3908671,4166691⟩,
  ⟨3908604,4166628⟩,
  ⟨3908538,4166566⟩,
  ⟨3908472,4166503⟩,
  ⟨3908406,4166441⟩,
  ⟨3908339,4166379⟩,
  ⟨3908273,4166316⟩,
  ⟨3908207,4166254⟩,
  ⟨3908141,4166192⟩,
  ⟨3908075,4166129⟩,
  ⟨3908008,4166067⟩,
  ⟨3907942,4166005⟩,
  ⟨3907876,4165943⟩,
  ⟨3907810,4165880⟩,
  ⟨3907744,4165818⟩,
  ⟨3907678,4165756⟩
]

theorem screenB570600Block07296_07328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07296 screenB570600Boundary07328 screenB570600Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7296 screenB570600Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07328_07360 : List CellEndpoint := [
  ⟨3907611,4165693⟩,
  ⟨3907545,4165631⟩,
  ⟨3907479,4165569⟩,
  ⟨3907413,4165507⟩,
  ⟨3907347,4165445⟩,
  ⟨3907281,4165382⟩,
  ⟨3907215,4165320⟩,
  ⟨3907149,4165258⟩,
  ⟨3907083,4165196⟩,
  ⟨3907017,4165133⟩,
  ⟨3906951,4165071⟩,
  ⟨3906885,4165009⟩,
  ⟨3906819,4164947⟩,
  ⟨3906752,4164885⟩,
  ⟨3906686,4164823⟩,
  ⟨3906620,4164760⟩,
  ⟨3906554,4164698⟩,
  ⟨3906488,4164636⟩,
  ⟨3906422,4164574⟩,
  ⟨3906356,4164512⟩,
  ⟨3906290,4164450⟩,
  ⟨3906225,4164388⟩,
  ⟨3906159,4164326⟩,
  ⟨3906093,4164264⟩,
  ⟨3906027,4164202⟩,
  ⟨3905961,4164139⟩,
  ⟨3905895,4164077⟩,
  ⟨3905829,4164015⟩,
  ⟨3905763,4163953⟩,
  ⟨3905697,4163891⟩,
  ⟨3905631,4163829⟩,
  ⟨3905565,4163767⟩
]

theorem screenB570600Block07328_07360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07328 screenB570600Boundary07360 screenB570600Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7328 screenB570600Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07360_07392 : List CellEndpoint := [
  ⟨3905499,4163705⟩,
  ⟨3905433,4163643⟩,
  ⟨3905368,4163581⟩,
  ⟨3905302,4163519⟩,
  ⟨3905236,4163457⟩,
  ⟨3905170,4163395⟩,
  ⟨3905104,4163333⟩,
  ⟨3905038,4163271⟩,
  ⟨3904973,4163209⟩,
  ⟨3904907,4163147⟩,
  ⟨3904841,4163085⟩,
  ⟨3904775,4163023⟩,
  ⟨3904709,4162962⟩,
  ⟨3904644,4162900⟩,
  ⟨3904578,4162838⟩,
  ⟨3904512,4162776⟩,
  ⟨3904446,4162714⟩,
  ⟨3904380,4162652⟩,
  ⟨3904315,4162590⟩,
  ⟨3904249,4162528⟩,
  ⟨3904183,4162466⟩,
  ⟨3904118,4162405⟩,
  ⟨3904052,4162343⟩,
  ⟨3903986,4162281⟩,
  ⟨3903920,4162219⟩,
  ⟨3903855,4162157⟩,
  ⟨3903789,4162095⟩,
  ⟨3903723,4162034⟩,
  ⟨3903658,4161972⟩,
  ⟨3903592,4161910⟩,
  ⟨3903526,4161848⟩,
  ⟨3903461,4161786⟩
]

theorem screenB570600Block07360_07392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07360 screenB570600Boundary07392 screenB570600Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7360 screenB570600Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07392_07424 : List CellEndpoint := [
  ⟨3903395,4161725⟩,
  ⟨3903330,4161663⟩,
  ⟨3903264,4161601⟩,
  ⟨3903198,4161539⟩,
  ⟨3903133,4161478⟩,
  ⟨3903067,4161416⟩,
  ⟨3903002,4161354⟩,
  ⟨3902936,4161292⟩,
  ⟨3902870,4161231⟩,
  ⟨3902805,4161169⟩,
  ⟨3902739,4161107⟩,
  ⟨3902674,4161046⟩,
  ⟨3902608,4160984⟩,
  ⟨3902543,4160922⟩,
  ⟨3902477,4160861⟩,
  ⟨3902412,4160799⟩,
  ⟨3902346,4160737⟩,
  ⟨3902281,4160676⟩,
  ⟨3902215,4160614⟩,
  ⟨3902150,4160552⟩,
  ⟨3902084,4160491⟩,
  ⟨3902019,4160429⟩,
  ⟨3901953,4160367⟩,
  ⟨3901888,4160306⟩,
  ⟨3901822,4160244⟩,
  ⟨3901757,4160183⟩,
  ⟨3901691,4160121⟩,
  ⟨3901626,4160059⟩,
  ⟨3901560,4159998⟩,
  ⟨3901495,4159936⟩,
  ⟨3901430,4159875⟩,
  ⟨3901364,4159813⟩
]

theorem screenB570600Block07392_07424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07392 screenB570600Boundary07424 screenB570600Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7392 screenB570600Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07424_07456 : List CellEndpoint := [
  ⟨3901299,4159752⟩,
  ⟨3901233,4159690⟩,
  ⟨3901168,4159629⟩,
  ⟨3901103,4159567⟩,
  ⟨3901037,4159506⟩,
  ⟨3900972,4159444⟩,
  ⟨3900907,4159383⟩,
  ⟨3900841,4159321⟩,
  ⟨3900776,4159260⟩,
  ⟨3900711,4159198⟩,
  ⟨3900645,4159137⟩,
  ⟨3900580,4159075⟩,
  ⟨3900515,4159014⟩,
  ⟨3900450,4158952⟩,
  ⟨3900384,4158891⟩,
  ⟨3900319,4158830⟩,
  ⟨3900254,4158768⟩,
  ⟨3900188,4158707⟩,
  ⟨3900123,4158645⟩,
  ⟨3900058,4158584⟩,
  ⟨3899993,4158523⟩,
  ⟨3899927,4158461⟩,
  ⟨3899862,4158400⟩,
  ⟨3899797,4158338⟩,
  ⟨3899732,4158277⟩,
  ⟨3899667,4158216⟩,
  ⟨3899601,4158154⟩,
  ⟨3899536,4158093⟩,
  ⟨3899471,4158032⟩,
  ⟨3899406,4157970⟩,
  ⟨3899341,4157909⟩,
  ⟨3899276,4157848⟩
]

theorem screenB570600Block07424_07456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07424 screenB570600Boundary07456 screenB570600Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7424 screenB570600Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07456_07488 : List CellEndpoint := [
  ⟨3899210,4157786⟩,
  ⟨3899145,4157725⟩,
  ⟨3899080,4157664⟩,
  ⟨3899015,4157603⟩,
  ⟨3898950,4157541⟩,
  ⟨3898885,4157480⟩,
  ⟨3898820,4157419⟩,
  ⟨3898755,4157358⟩,
  ⟨3898690,4157296⟩,
  ⟨3898624,4157235⟩,
  ⟨3898559,4157174⟩,
  ⟨3898494,4157113⟩,
  ⟨3898429,4157051⟩,
  ⟨3898364,4156990⟩,
  ⟨3898299,4156929⟩,
  ⟨3898234,4156868⟩,
  ⟨3898169,4156807⟩,
  ⟨3898104,4156746⟩,
  ⟨3898039,4156684⟩,
  ⟨3897974,4156623⟩,
  ⟨3897909,4156562⟩,
  ⟨3897844,4156501⟩,
  ⟨3897779,4156440⟩,
  ⟨3897714,4156379⟩,
  ⟨3897649,4156318⟩,
  ⟨3897584,4156256⟩,
  ⟨3897519,4156195⟩,
  ⟨3897454,4156134⟩,
  ⟨3897389,4156073⟩,
  ⟨3897324,4156012⟩,
  ⟨3897259,4155951⟩,
  ⟨3897195,4155890⟩
]

theorem screenB570600Block07456_07488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07456 screenB570600Boundary07488 screenB570600Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7456 screenB570600Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07488_07520 : List CellEndpoint := [
  ⟨3897130,4155829⟩,
  ⟨3897065,4155768⟩,
  ⟨3897000,4155707⟩,
  ⟨3896935,4155646⟩,
  ⟨3896870,4155585⟩,
  ⟨3896805,4155524⟩,
  ⟨3896740,4155463⟩,
  ⟨3896676,4155402⟩,
  ⟨3896611,4155341⟩,
  ⟨3896546,4155280⟩,
  ⟨3896481,4155219⟩,
  ⟨3896416,4155158⟩,
  ⟨3896351,4155097⟩,
  ⟨3896287,4155036⟩,
  ⟨3896222,4154975⟩,
  ⟨3896157,4154914⟩,
  ⟨3896092,4154853⟩,
  ⟨3896027,4154792⟩,
  ⟨3895963,4154731⟩,
  ⟨3895898,4154670⟩,
  ⟨3895833,4154609⟩,
  ⟨3895768,4154548⟩,
  ⟨3895704,4154487⟩,
  ⟨3895639,4154426⟩,
  ⟨3895574,4154366⟩,
  ⟨3895510,4154305⟩,
  ⟨3895445,4154244⟩,
  ⟨3895380,4154183⟩,
  ⟨3895315,4154122⟩,
  ⟨3895251,4154061⟩,
  ⟨3895186,4154000⟩,
  ⟨3895121,4153940⟩
]

theorem screenB570600Block07488_07520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07488 screenB570600Boundary07520 screenB570600Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7488 screenB570600Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07520_07552 : List CellEndpoint := [
  ⟨3895057,4153879⟩,
  ⟨3894992,4153818⟩,
  ⟨3894927,4153757⟩,
  ⟨3894863,4153696⟩,
  ⟨3894798,4153635⟩,
  ⟨3894733,4153575⟩,
  ⟨3894669,4153514⟩,
  ⟨3894604,4153453⟩,
  ⟨3894540,4153392⟩,
  ⟨3894475,4153332⟩,
  ⟨3894410,4153271⟩,
  ⟨3894346,4153210⟩,
  ⟨3894281,4153149⟩,
  ⟨3894217,4153089⟩,
  ⟨3894152,4153028⟩,
  ⟨3894088,4152967⟩,
  ⟨3894023,4152906⟩,
  ⟨3893959,4152846⟩,
  ⟨3893894,4152785⟩,
  ⟨3893829,4152724⟩,
  ⟨3893765,4152664⟩,
  ⟨3893700,4152603⟩,
  ⟨3893636,4152542⟩,
  ⟨3893571,4152482⟩,
  ⟨3893507,4152421⟩,
  ⟨3893443,4152360⟩,
  ⟨3893378,4152300⟩,
  ⟨3893314,4152239⟩,
  ⟨3893249,4152178⟩,
  ⟨3893185,4152118⟩,
  ⟨3893120,4152057⟩,
  ⟨3893056,4151997⟩
]

theorem screenB570600Block07520_07552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07520 screenB570600Boundary07552 screenB570600Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7520 screenB570600Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07552_07584 : List CellEndpoint := [
  ⟨3892991,4151936⟩,
  ⟨3892927,4151875⟩,
  ⟨3892863,4151815⟩,
  ⟨3892798,4151754⟩,
  ⟨3892734,4151694⟩,
  ⟨3892669,4151633⟩,
  ⟨3892605,4151573⟩,
  ⟨3892541,4151512⟩,
  ⟨3892476,4151452⟩,
  ⟨3892412,4151391⟩,
  ⟨3892348,4151330⟩,
  ⟨3892283,4151270⟩,
  ⟨3892219,4151209⟩,
  ⟨3892155,4151149⟩,
  ⟨3892090,4151088⟩,
  ⟨3892026,4151028⟩,
  ⟨3891962,4150967⟩,
  ⟨3891897,4150907⟩,
  ⟨3891833,4150847⟩,
  ⟨3891769,4150786⟩,
  ⟨3891704,4150726⟩,
  ⟨3891640,4150665⟩,
  ⟨3891576,4150605⟩,
  ⟨3891512,4150544⟩,
  ⟨3891447,4150484⟩,
  ⟨3891383,4150423⟩,
  ⟨3891319,4150363⟩,
  ⟨3891255,4150303⟩,
  ⟨3891190,4150242⟩,
  ⟨3891126,4150182⟩,
  ⟨3891062,4150121⟩,
  ⟨3890998,4150061⟩
]

theorem screenB570600Block07552_07584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07552 screenB570600Boundary07584 screenB570600Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7552 screenB570600Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07584_07616 : List CellEndpoint := [
  ⟨3890934,4150001⟩,
  ⟨3890869,4149940⟩,
  ⟨3890805,4149880⟩,
  ⟨3890741,4149820⟩,
  ⟨3890677,4149759⟩,
  ⟨3890613,4149699⟩,
  ⟨3890549,4149639⟩,
  ⟨3890484,4149578⟩,
  ⟨3890420,4149518⟩,
  ⟨3890356,4149458⟩,
  ⟨3890292,4149397⟩,
  ⟨3890228,4149337⟩,
  ⟨3890164,4149277⟩,
  ⟨3890100,4149217⟩,
  ⟨3890036,4149156⟩,
  ⟨3889971,4149096⟩,
  ⟨3889907,4149036⟩,
  ⟨3889843,4148976⟩,
  ⟨3889779,4148915⟩,
  ⟨3889715,4148855⟩,
  ⟨3889651,4148795⟩,
  ⟨3889587,4148735⟩,
  ⟨3889523,4148674⟩,
  ⟨3889459,4148614⟩,
  ⟨3889395,4148554⟩,
  ⟨3889331,4148494⟩,
  ⟨3889267,4148434⟩,
  ⟨3889203,4148374⟩,
  ⟨3889139,4148313⟩,
  ⟨3889075,4148253⟩,
  ⟨3889011,4148193⟩,
  ⟨3888947,4148133⟩
]

theorem screenB570600Block07584_07616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07584 screenB570600Boundary07616 screenB570600Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7584 screenB570600Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07616_07648 : List CellEndpoint := [
  ⟨3888883,4148073⟩,
  ⟨3888819,4148013⟩,
  ⟨3888755,4147953⟩,
  ⟨3888691,4147892⟩,
  ⟨3888627,4147832⟩,
  ⟨3888564,4147772⟩,
  ⟨3888500,4147712⟩,
  ⟨3888436,4147652⟩,
  ⟨3888372,4147592⟩,
  ⟨3888308,4147532⟩,
  ⟨3888244,4147472⟩,
  ⟨3888180,4147412⟩,
  ⟨3888116,4147352⟩,
  ⟨3888052,4147292⟩,
  ⟨3887989,4147232⟩,
  ⟨3887925,4147172⟩,
  ⟨3887861,4147112⟩,
  ⟨3887797,4147052⟩,
  ⟨3887733,4146992⟩,
  ⟨3887669,4146932⟩,
  ⟨3887606,4146872⟩,
  ⟨3887542,4146812⟩,
  ⟨3887478,4146752⟩,
  ⟨3887414,4146692⟩,
  ⟨3887350,4146632⟩,
  ⟨3887287,4146572⟩,
  ⟨3887223,4146512⟩,
  ⟨3887159,4146452⟩,
  ⟨3887095,4146392⟩,
  ⟨3887032,4146332⟩,
  ⟨3886968,4146272⟩,
  ⟨3886904,4146212⟩
]

theorem screenB570600Block07616_07648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07616 screenB570600Boundary07648 screenB570600Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7616 screenB570600Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07648_07680 : List CellEndpoint := [
  ⟨3886840,4146152⟩,
  ⟨3886777,4146092⟩,
  ⟨3886713,4146032⟩,
  ⟨3886649,4145972⟩,
  ⟨3886586,4145913⟩,
  ⟨3886522,4145853⟩,
  ⟨3886458,4145793⟩,
  ⟨3886394,4145733⟩,
  ⟨3886331,4145673⟩,
  ⟨3886267,4145613⟩,
  ⟨3886204,4145553⟩,
  ⟨3886140,4145494⟩,
  ⟨3886076,4145434⟩,
  ⟨3886013,4145374⟩,
  ⟨3885949,4145314⟩,
  ⟨3885885,4145254⟩,
  ⟨3885822,4145194⟩,
  ⟨3885758,4145135⟩,
  ⟨3885695,4145075⟩,
  ⟨3885631,4145015⟩,
  ⟨3885567,4144955⟩,
  ⟨3885504,4144896⟩,
  ⟨3885440,4144836⟩,
  ⟨3885377,4144776⟩,
  ⟨3885313,4144716⟩,
  ⟨3885250,4144657⟩,
  ⟨3885186,4144597⟩,
  ⟨3885123,4144537⟩,
  ⟨3885059,4144477⟩,
  ⟨3884995,4144418⟩,
  ⟨3884932,4144358⟩,
  ⟨3884868,4144298⟩
]

theorem screenB570600Block07648_07680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07648 screenB570600Boundary07680 screenB570600Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7648 screenB570600Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07680_07712 : List CellEndpoint := [
  ⟨3884805,4144239⟩,
  ⟨3884741,4144179⟩,
  ⟨3884678,4144119⟩,
  ⟨3884615,4144060⟩,
  ⟨3884551,4144000⟩,
  ⟨3884488,4143940⟩,
  ⟨3884424,4143881⟩,
  ⟨3884361,4143821⟩,
  ⟨3884297,4143761⟩,
  ⟨3884234,4143702⟩,
  ⟨3884170,4143642⟩,
  ⟨3884107,4143583⟩,
  ⟨3884044,4143523⟩,
  ⟨3883980,4143463⟩,
  ⟨3883917,4143404⟩,
  ⟨3883853,4143344⟩,
  ⟨3883790,4143285⟩,
  ⟨3883727,4143225⟩,
  ⟨3883663,4143165⟩,
  ⟨3883600,4143106⟩,
  ⟨3883536,4143046⟩,
  ⟨3883473,4142987⟩,
  ⟨3883410,4142927⟩,
  ⟨3883346,4142868⟩,
  ⟨3883283,4142808⟩,
  ⟨3883220,4142749⟩,
  ⟨3883156,4142689⟩,
  ⟨3883093,4142630⟩,
  ⟨3883030,4142570⟩,
  ⟨3882967,4142511⟩,
  ⟨3882903,4142451⟩,
  ⟨3882840,4142392⟩
]

theorem screenB570600Block07680_07712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07680 screenB570600Boundary07712 screenB570600Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7680 screenB570600Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07712_07744 : List CellEndpoint := [
  ⟨3882777,4142332⟩,
  ⟨3882713,4142273⟩,
  ⟨3882650,4142213⟩,
  ⟨3882587,4142154⟩,
  ⟨3882524,4142095⟩,
  ⟨3882460,4142035⟩,
  ⟨3882397,4141976⟩,
  ⟨3882334,4141916⟩,
  ⟨3882271,4141857⟩,
  ⟨3882208,4141797⟩,
  ⟨3882144,4141738⟩,
  ⟨3882081,4141679⟩,
  ⟨3882018,4141619⟩,
  ⟨3881955,4141560⟩,
  ⟨3881892,4141501⟩,
  ⟨3881829,4141441⟩,
  ⟨3881765,4141382⟩,
  ⟨3881702,4141323⟩,
  ⟨3881639,4141263⟩,
  ⟨3881576,4141204⟩,
  ⟨3881513,4141145⟩,
  ⟨3881450,4141085⟩,
  ⟨3881387,4141026⟩,
  ⟨3881323,4140967⟩,
  ⟨3881260,4140907⟩,
  ⟨3881197,4140848⟩,
  ⟨3881134,4140789⟩,
  ⟨3881071,4140729⟩,
  ⟨3881008,4140670⟩,
  ⟨3880945,4140611⟩,
  ⟨3880882,4140552⟩,
  ⟨3880819,4140492⟩
]

theorem screenB570600Block07712_07744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07712 screenB570600Boundary07744 screenB570600Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7712 screenB570600Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07744_07776 : List CellEndpoint := [
  ⟨3880756,4140433⟩,
  ⟨3880693,4140374⟩,
  ⟨3880630,4140315⟩,
  ⟨3880567,4140255⟩,
  ⟨3880504,4140196⟩,
  ⟨3880441,4140137⟩,
  ⟨3880378,4140078⟩,
  ⟨3880315,4140019⟩,
  ⟨3880252,4139959⟩,
  ⟨3880189,4139900⟩,
  ⟨3880126,4139841⟩,
  ⟨3880063,4139782⟩,
  ⟨3880000,4139723⟩,
  ⟨3879937,4139664⟩,
  ⟨3879874,4139604⟩,
  ⟨3879811,4139545⟩,
  ⟨3879748,4139486⟩,
  ⟨3879685,4139427⟩,
  ⟨3879622,4139368⟩,
  ⟨3879559,4139309⟩,
  ⟨3879496,4139250⟩,
  ⟨3879433,4139191⟩,
  ⟨3879371,4139132⟩,
  ⟨3879308,4139072⟩,
  ⟨3879245,4139013⟩,
  ⟨3879182,4138954⟩,
  ⟨3879119,4138895⟩,
  ⟨3879056,4138836⟩,
  ⟨3878993,4138777⟩,
  ⟨3878931,4138718⟩,
  ⟨3878868,4138659⟩,
  ⟨3878805,4138600⟩
]

theorem screenB570600Block07744_07776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07744 screenB570600Boundary07776 screenB570600Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7744 screenB570600Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07776_07808 : List CellEndpoint := [
  ⟨3878742,4138541⟩,
  ⟨3878679,4138482⟩,
  ⟨3878616,4138423⟩,
  ⟨3878554,4138364⟩,
  ⟨3878491,4138305⟩,
  ⟨3878428,4138246⟩,
  ⟨3878365,4138187⟩,
  ⟨3878303,4138128⟩,
  ⟨3878240,4138069⟩,
  ⟨3878177,4138010⟩,
  ⟨3878114,4137951⟩,
  ⟨3878052,4137892⟩,
  ⟨3877989,4137833⟩,
  ⟨3877926,4137774⟩,
  ⟨3877863,4137715⟩,
  ⟨3877801,4137656⟩,
  ⟨3877738,4137598⟩,
  ⟨3877675,4137539⟩,
  ⟨3877613,4137480⟩,
  ⟨3877550,4137421⟩,
  ⟨3877487,4137362⟩,
  ⟨3877424,4137303⟩,
  ⟨3877362,4137244⟩,
  ⟨3877299,4137185⟩,
  ⟨3877236,4137126⟩,
  ⟨3877174,4137068⟩,
  ⟨3877111,4137009⟩,
  ⟨3877049,4136950⟩,
  ⟨3876986,4136891⟩,
  ⟨3876923,4136832⟩,
  ⟨3876861,4136773⟩,
  ⟨3876798,4136715⟩
]

theorem screenB570600Block07776_07808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07776 screenB570600Boundary07808 screenB570600Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7776 screenB570600Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07808_07840 : List CellEndpoint := [
  ⟨3876736,4136656⟩,
  ⟨3876673,4136597⟩,
  ⟨3876610,4136538⟩,
  ⟨3876548,4136479⟩,
  ⟨3876485,4136421⟩,
  ⟨3876423,4136362⟩,
  ⟨3876360,4136303⟩,
  ⟨3876298,4136244⟩,
  ⟨3876235,4136186⟩,
  ⟨3876172,4136127⟩,
  ⟨3876110,4136068⟩,
  ⟨3876047,4136009⟩,
  ⟨3875985,4135951⟩,
  ⟨3875922,4135892⟩,
  ⟨3875860,4135833⟩,
  ⟨3875797,4135775⟩,
  ⟨3875735,4135716⟩,
  ⟨3875672,4135657⟩,
  ⟨3875610,4135598⟩,
  ⟨3875547,4135540⟩,
  ⟨3875485,4135481⟩,
  ⟨3875422,4135422⟩,
  ⟨3875360,4135364⟩,
  ⟨3875298,4135305⟩,
  ⟨3875235,4135247⟩,
  ⟨3875173,4135188⟩,
  ⟨3875110,4135129⟩,
  ⟨3875048,4135071⟩,
  ⟨3874986,4135012⟩,
  ⟨3874923,4134953⟩,
  ⟨3874861,4134895⟩,
  ⟨3874798,4134836⟩
]

theorem screenB570600Block07808_07840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07808 screenB570600Boundary07840 screenB570600Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7808 screenB570600Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07840_07872 : List CellEndpoint := [
  ⟨3874736,4134778⟩,
  ⟨3874674,4134719⟩,
  ⟨3874611,4134660⟩,
  ⟨3874549,4134602⟩,
  ⟨3874487,4134543⟩,
  ⟨3874424,4134485⟩,
  ⟨3874362,4134426⟩,
  ⟨3874300,4134368⟩,
  ⟨3874237,4134309⟩,
  ⟨3874175,4134251⟩,
  ⟨3874113,4134192⟩,
  ⟨3874050,4134134⟩,
  ⟨3873988,4134075⟩,
  ⟨3873926,4134017⟩,
  ⟨3873863,4133958⟩,
  ⟨3873801,4133900⟩,
  ⟨3873739,4133841⟩,
  ⟨3873677,4133783⟩,
  ⟨3873614,4133724⟩,
  ⟨3873552,4133666⟩,
  ⟨3873490,4133607⟩,
  ⟨3873428,4133549⟩,
  ⟨3873365,4133490⟩,
  ⟨3873303,4133432⟩,
  ⟨3873241,4133373⟩,
  ⟨3873179,4133315⟩,
  ⟨3873117,4133257⟩,
  ⟨3873054,4133198⟩,
  ⟨3872992,4133140⟩,
  ⟨3872930,4133081⟩,
  ⟨3872868,4133023⟩,
  ⟨3872806,4132965⟩
]

theorem screenB570600Block07840_07872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07840 screenB570600Boundary07872 screenB570600Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7840 screenB570600Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07872_07904 : List CellEndpoint := [
  ⟨3872743,4132906⟩,
  ⟨3872681,4132848⟩,
  ⟨3872619,4132790⟩,
  ⟨3872557,4132731⟩,
  ⟨3872495,4132673⟩,
  ⟨3872433,4132614⟩,
  ⟨3872371,4132556⟩,
  ⟨3872309,4132498⟩,
  ⟨3872246,4132439⟩,
  ⟨3872184,4132381⟩,
  ⟨3872122,4132323⟩,
  ⟨3872060,4132265⟩,
  ⟨3871998,4132206⟩,
  ⟨3871936,4132148⟩,
  ⟨3871874,4132090⟩,
  ⟨3871812,4132031⟩,
  ⟨3871750,4131973⟩,
  ⟨3871688,4131915⟩,
  ⟨3871626,4131857⟩,
  ⟨3871564,4131798⟩,
  ⟨3871502,4131740⟩,
  ⟨3871440,4131682⟩,
  ⟨3871378,4131624⟩,
  ⟨3871316,4131565⟩,
  ⟨3871254,4131507⟩,
  ⟨3871192,4131449⟩,
  ⟨3871130,4131391⟩,
  ⟨3871068,4131333⟩,
  ⟨3871006,4131274⟩,
  ⟨3870944,4131216⟩,
  ⟨3870882,4131158⟩,
  ⟨3870820,4131100⟩
]

theorem screenB570600Block07872_07904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07872 screenB570600Boundary07904 screenB570600Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7872 screenB570600Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07904_07936 : List CellEndpoint := [
  ⟨3870758,4131042⟩,
  ⟨3870696,4130984⟩,
  ⟨3870634,4130925⟩,
  ⟨3870572,4130867⟩,
  ⟨3870510,4130809⟩,
  ⟨3870448,4130751⟩,
  ⟨3870386,4130693⟩,
  ⟨3870324,4130635⟩,
  ⟨3870263,4130577⟩,
  ⟨3870201,4130519⟩,
  ⟨3870139,4130460⟩,
  ⟨3870077,4130402⟩,
  ⟨3870015,4130344⟩,
  ⟨3869953,4130286⟩,
  ⟨3869891,4130228⟩,
  ⟨3869830,4130170⟩,
  ⟨3869768,4130112⟩,
  ⟨3869706,4130054⟩,
  ⟨3869644,4129996⟩,
  ⟨3869582,4129938⟩,
  ⟨3869520,4129880⟩,
  ⟨3869459,4129822⟩,
  ⟨3869397,4129764⟩,
  ⟨3869335,4129706⟩,
  ⟨3869273,4129648⟩,
  ⟨3869211,4129590⟩,
  ⟨3869150,4129532⟩,
  ⟨3869088,4129474⟩,
  ⟨3869026,4129416⟩,
  ⟨3868964,4129358⟩,
  ⟨3868903,4129300⟩,
  ⟨3868841,4129242⟩
]

theorem screenB570600Block07904_07936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07904 screenB570600Boundary07936 screenB570600Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7904 screenB570600Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07936_07968 : List CellEndpoint := [
  ⟨3868779,4129184⟩,
  ⟨3868718,4129126⟩,
  ⟨3868656,4129068⟩,
  ⟨3868594,4129010⟩,
  ⟨3868532,4128952⟩,
  ⟨3868471,4128894⟩,
  ⟨3868409,4128836⟩,
  ⟨3868347,4128778⟩,
  ⟨3868286,4128721⟩,
  ⟨3868224,4128663⟩,
  ⟨3868162,4128605⟩,
  ⟨3868101,4128547⟩,
  ⟨3868039,4128489⟩,
  ⟨3867977,4128431⟩,
  ⟨3867916,4128373⟩,
  ⟨3867854,4128315⟩,
  ⟨3867792,4128258⟩,
  ⟨3867731,4128200⟩,
  ⟨3867669,4128142⟩,
  ⟨3867608,4128084⟩,
  ⟨3867546,4128026⟩,
  ⟨3867484,4127968⟩,
  ⟨3867423,4127911⟩,
  ⟨3867361,4127853⟩,
  ⟨3867300,4127795⟩,
  ⟨3867238,4127737⟩,
  ⟨3867177,4127680⟩,
  ⟨3867115,4127622⟩,
  ⟨3867054,4127564⟩,
  ⟨3866992,4127506⟩,
  ⟨3866930,4127448⟩,
  ⟨3866869,4127391⟩
]

theorem screenB570600Block07936_07968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07936 screenB570600Boundary07968 screenB570600Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7936 screenB570600Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07968_08000 : List CellEndpoint := [
  ⟨3866807,4127333⟩,
  ⟨3866746,4127275⟩,
  ⟨3866684,4127217⟩,
  ⟨3866623,4127160⟩,
  ⟨3866561,4127102⟩,
  ⟨3866500,4127044⟩,
  ⟨3866439,4126987⟩,
  ⟨3866377,4126929⟩,
  ⟨3866316,4126871⟩,
  ⟨3866254,4126814⟩,
  ⟨3866193,4126756⟩,
  ⟨3866131,4126698⟩,
  ⟨3866070,4126641⟩,
  ⟨3866008,4126583⟩,
  ⟨3865947,4126525⟩,
  ⟨3865886,4126468⟩,
  ⟨3865824,4126410⟩,
  ⟨3865763,4126352⟩,
  ⟨3865701,4126295⟩,
  ⟨3865640,4126237⟩,
  ⟨3865579,4126179⟩,
  ⟨3865517,4126122⟩,
  ⟨3865456,4126064⟩,
  ⟨3865394,4126007⟩,
  ⟨3865333,4125949⟩,
  ⟨3865272,4125891⟩,
  ⟨3865210,4125834⟩,
  ⟨3865149,4125776⟩,
  ⟨3865088,4125719⟩,
  ⟨3865026,4125661⟩,
  ⟨3864965,4125604⟩,
  ⟨3864904,4125546⟩
]

theorem screenB570600Block07968_08000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07968 screenB570600Boundary08000 screenB570600Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 7968 screenB570600Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08000_08032 : List CellEndpoint := [
  ⟨3864842,4125489⟩,
  ⟨3864781,4125431⟩,
  ⟨3864720,4125374⟩,
  ⟨3864659,4125316⟩,
  ⟨3864597,4125259⟩,
  ⟨3864536,4125201⟩,
  ⟨3864475,4125144⟩,
  ⟨3864414,4125086⟩,
  ⟨3864352,4125029⟩,
  ⟨3864291,4124971⟩,
  ⟨3864230,4124914⟩,
  ⟨3864169,4124856⟩,
  ⟨3864107,4124799⟩,
  ⟨3864046,4124741⟩,
  ⟨3863985,4124684⟩,
  ⟨3863924,4124626⟩,
  ⟨3863862,4124569⟩,
  ⟨3863801,4124511⟩,
  ⟨3863740,4124454⟩,
  ⟨3863679,4124397⟩,
  ⟨3863618,4124339⟩,
  ⟨3863557,4124282⟩,
  ⟨3863495,4124224⟩,
  ⟨3863434,4124167⟩,
  ⟨3863373,4124110⟩,
  ⟨3863312,4124052⟩,
  ⟨3863251,4123995⟩,
  ⟨3863190,4123938⟩,
  ⟨3863129,4123880⟩,
  ⟨3863067,4123823⟩,
  ⟨3863006,4123766⟩,
  ⟨3862945,4123708⟩
]

theorem screenB570600Block08000_08032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08000 screenB570600Boundary08032 screenB570600Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8000 screenB570600Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08032_08064 : List CellEndpoint := [
  ⟨3862884,4123651⟩,
  ⟨3862823,4123594⟩,
  ⟨3862762,4123536⟩,
  ⟨3862701,4123479⟩,
  ⟨3862640,4123422⟩,
  ⟨3862579,4123364⟩,
  ⟨3862518,4123307⟩,
  ⟨3862457,4123250⟩,
  ⟨3862396,4123192⟩,
  ⟨3862335,4123135⟩,
  ⟨3862273,4123078⟩,
  ⟨3862212,4123021⟩,
  ⟨3862151,4122963⟩,
  ⟨3862090,4122906⟩,
  ⟨3862029,4122849⟩,
  ⟨3861968,4122792⟩,
  ⟨3861907,4122734⟩,
  ⟨3861846,4122677⟩,
  ⟨3861785,4122620⟩,
  ⟨3861725,4122563⟩,
  ⟨3861664,4122506⟩,
  ⟨3861603,4122448⟩,
  ⟨3861542,4122391⟩,
  ⟨3861481,4122334⟩,
  ⟨3861420,4122277⟩,
  ⟨3861359,4122220⟩,
  ⟨3861298,4122163⟩,
  ⟨3861237,4122105⟩,
  ⟨3861176,4122048⟩,
  ⟨3861115,4121991⟩,
  ⟨3861054,4121934⟩,
  ⟨3860993,4121877⟩
]

theorem screenB570600Block08032_08064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08032 screenB570600Boundary08064 screenB570600Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8032 screenB570600Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08064_08096 : List CellEndpoint := [
  ⟨3860933,4121820⟩,
  ⟨3860872,4121763⟩,
  ⟨3860811,4121705⟩,
  ⟨3860750,4121648⟩,
  ⟨3860689,4121591⟩,
  ⟨3860628,4121534⟩,
  ⟨3860567,4121477⟩,
  ⟨3860506,4121420⟩,
  ⟨3860446,4121363⟩,
  ⟨3860385,4121306⟩,
  ⟨3860324,4121249⟩,
  ⟨3860263,4121192⟩,
  ⟨3860202,4121135⟩,
  ⟨3860142,4121078⟩,
  ⟨3860081,4121021⟩,
  ⟨3860020,4120964⟩,
  ⟨3859959,4120907⟩,
  ⟨3859898,4120850⟩,
  ⟨3859838,4120793⟩,
  ⟨3859777,4120736⟩,
  ⟨3859716,4120679⟩,
  ⟨3859655,4120622⟩,
  ⟨3859595,4120565⟩,
  ⟨3859534,4120508⟩,
  ⟨3859473,4120451⟩,
  ⟨3859412,4120394⟩,
  ⟨3859352,4120337⟩,
  ⟨3859291,4120280⟩,
  ⟨3859230,4120223⟩,
  ⟨3859170,4120166⟩,
  ⟨3859109,4120109⟩,
  ⟨3859048,4120052⟩
]

theorem screenB570600Block08064_08096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08064 screenB570600Boundary08096 screenB570600Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8064 screenB570600Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08096_08128 : List CellEndpoint := [
  ⟨3858988,4119995⟩,
  ⟨3858927,4119938⟩,
  ⟨3858866,4119881⟩,
  ⟨3858806,4119824⟩,
  ⟨3858745,4119767⟩,
  ⟨3858684,4119711⟩,
  ⟨3858624,4119654⟩,
  ⟨3858563,4119597⟩,
  ⟨3858502,4119540⟩,
  ⟨3858442,4119483⟩,
  ⟨3858381,4119426⟩,
  ⟨3858321,4119369⟩,
  ⟨3858260,4119312⟩,
  ⟨3858199,4119256⟩,
  ⟨3858139,4119199⟩,
  ⟨3858078,4119142⟩,
  ⟨3858018,4119085⟩,
  ⟨3857957,4119028⟩,
  ⟨3857896,4118972⟩,
  ⟨3857836,4118915⟩,
  ⟨3857775,4118858⟩,
  ⟨3857715,4118801⟩,
  ⟨3857654,4118744⟩,
  ⟨3857594,4118688⟩,
  ⟨3857533,4118631⟩,
  ⟨3857473,4118574⟩,
  ⟨3857412,4118517⟩,
  ⟨3857352,4118461⟩,
  ⟨3857291,4118404⟩,
  ⟨3857231,4118347⟩,
  ⟨3857170,4118290⟩,
  ⟨3857110,4118234⟩
]

theorem screenB570600Block08096_08128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08096 screenB570600Boundary08128 screenB570600Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8096 screenB570600Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08128_08160 : List CellEndpoint := [
  ⟨3857049,4118177⟩,
  ⟨3856989,4118120⟩,
  ⟨3856928,4118063⟩,
  ⟨3856868,4118007⟩,
  ⟨3856807,4117950⟩,
  ⟨3856747,4117893⟩,
  ⟨3856686,4117837⟩,
  ⟨3856626,4117780⟩,
  ⟨3856565,4117723⟩,
  ⟨3856505,4117667⟩,
  ⟨3856445,4117610⟩,
  ⟨3856384,4117553⟩,
  ⟨3856324,4117497⟩,
  ⟨3856263,4117440⟩,
  ⟨3856203,4117383⟩,
  ⟨3856143,4117327⟩,
  ⟨3856082,4117270⟩,
  ⟨3856022,4117214⟩,
  ⟨3855962,4117157⟩,
  ⟨3855901,4117100⟩,
  ⟨3855841,4117044⟩,
  ⟨3855780,4116987⟩,
  ⟨3855720,4116931⟩,
  ⟨3855660,4116874⟩,
  ⟨3855599,4116817⟩,
  ⟨3855539,4116761⟩,
  ⟨3855479,4116704⟩,
  ⟨3855419,4116648⟩,
  ⟨3855358,4116591⟩,
  ⟨3855298,4116535⟩,
  ⟨3855238,4116478⟩,
  ⟨3855177,4116422⟩
]

theorem screenB570600Block08128_08160 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08128 screenB570600Boundary08160 screenB570600Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8128 screenB570600Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows08160_08192 : List CellEndpoint := [
  ⟨3855117,4116365⟩,
  ⟨3855057,4116309⟩,
  ⟨3854997,4116252⟩,
  ⟨3854936,4116196⟩,
  ⟨3854876,4116139⟩,
  ⟨3854816,4116083⟩,
  ⟨3854756,4116026⟩,
  ⟨3854695,4115970⟩,
  ⟨3854635,4115913⟩,
  ⟨3854575,4115857⟩,
  ⟨3854515,4115800⟩,
  ⟨3854455,4115744⟩,
  ⟨3854394,4115687⟩,
  ⟨3854334,4115631⟩,
  ⟨3854274,4115574⟩,
  ⟨3854214,4115518⟩,
  ⟨3854154,4115462⟩,
  ⟨3854093,4115405⟩,
  ⟨3854033,4115349⟩,
  ⟨3853973,4115292⟩,
  ⟨3853913,4115236⟩,
  ⟨3853853,4115180⟩,
  ⟨3853793,4115123⟩,
  ⟨3853733,4115067⟩,
  ⟨3853672,4115010⟩,
  ⟨3853612,4114954⟩,
  ⟨3853552,4114898⟩,
  ⟨3853492,4114841⟩,
  ⟨3853432,4114785⟩,
  ⟨3853372,4114729⟩,
  ⟨3853312,4114672⟩,
  ⟨3853252,4114616⟩
]

theorem screenB570600Block08160_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08160 screenB570600Boundary08192 screenB570600Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 8160 screenB570600Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows07168_07232 : List CellEndpoint := screenB570600Rows07168_07200++screenB570600Rows07200_07232
theorem screenB570600Block07168_07232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07168 screenB570600Boundary07232 screenB570600Rows07168_07232 :=
  screenB570600Block07168_07200.append screenB570600Block07200_07232

def screenB570600Rows07232_07296 : List CellEndpoint := screenB570600Rows07232_07264++screenB570600Rows07264_07296
theorem screenB570600Block07232_07296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07232 screenB570600Boundary07296 screenB570600Rows07232_07296 :=
  screenB570600Block07232_07264.append screenB570600Block07264_07296

def screenB570600Rows07168_07296 : List CellEndpoint := screenB570600Rows07168_07232++screenB570600Rows07232_07296
theorem screenB570600Block07168_07296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07168 screenB570600Boundary07296 screenB570600Rows07168_07296 :=
  screenB570600Block07168_07232.append screenB570600Block07232_07296

def screenB570600Rows07296_07360 : List CellEndpoint := screenB570600Rows07296_07328++screenB570600Rows07328_07360
theorem screenB570600Block07296_07360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07296 screenB570600Boundary07360 screenB570600Rows07296_07360 :=
  screenB570600Block07296_07328.append screenB570600Block07328_07360

def screenB570600Rows07360_07424 : List CellEndpoint := screenB570600Rows07360_07392++screenB570600Rows07392_07424
theorem screenB570600Block07360_07424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07360 screenB570600Boundary07424 screenB570600Rows07360_07424 :=
  screenB570600Block07360_07392.append screenB570600Block07392_07424

def screenB570600Rows07296_07424 : List CellEndpoint := screenB570600Rows07296_07360++screenB570600Rows07360_07424
theorem screenB570600Block07296_07424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07296 screenB570600Boundary07424 screenB570600Rows07296_07424 :=
  screenB570600Block07296_07360.append screenB570600Block07360_07424

def screenB570600Rows07168_07424 : List CellEndpoint := screenB570600Rows07168_07296++screenB570600Rows07296_07424
theorem screenB570600Block07168_07424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07168 screenB570600Boundary07424 screenB570600Rows07168_07424 :=
  screenB570600Block07168_07296.append screenB570600Block07296_07424

def screenB570600Rows07424_07488 : List CellEndpoint := screenB570600Rows07424_07456++screenB570600Rows07456_07488
theorem screenB570600Block07424_07488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07424 screenB570600Boundary07488 screenB570600Rows07424_07488 :=
  screenB570600Block07424_07456.append screenB570600Block07456_07488

def screenB570600Rows07488_07552 : List CellEndpoint := screenB570600Rows07488_07520++screenB570600Rows07520_07552
theorem screenB570600Block07488_07552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07488 screenB570600Boundary07552 screenB570600Rows07488_07552 :=
  screenB570600Block07488_07520.append screenB570600Block07520_07552

def screenB570600Rows07424_07552 : List CellEndpoint := screenB570600Rows07424_07488++screenB570600Rows07488_07552
theorem screenB570600Block07424_07552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07424 screenB570600Boundary07552 screenB570600Rows07424_07552 :=
  screenB570600Block07424_07488.append screenB570600Block07488_07552

def screenB570600Rows07552_07616 : List CellEndpoint := screenB570600Rows07552_07584++screenB570600Rows07584_07616
theorem screenB570600Block07552_07616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07552 screenB570600Boundary07616 screenB570600Rows07552_07616 :=
  screenB570600Block07552_07584.append screenB570600Block07584_07616

def screenB570600Rows07616_07680 : List CellEndpoint := screenB570600Rows07616_07648++screenB570600Rows07648_07680
theorem screenB570600Block07616_07680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07616 screenB570600Boundary07680 screenB570600Rows07616_07680 :=
  screenB570600Block07616_07648.append screenB570600Block07648_07680

def screenB570600Rows07552_07680 : List CellEndpoint := screenB570600Rows07552_07616++screenB570600Rows07616_07680
theorem screenB570600Block07552_07680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07552 screenB570600Boundary07680 screenB570600Rows07552_07680 :=
  screenB570600Block07552_07616.append screenB570600Block07616_07680

def screenB570600Rows07424_07680 : List CellEndpoint := screenB570600Rows07424_07552++screenB570600Rows07552_07680
theorem screenB570600Block07424_07680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07424 screenB570600Boundary07680 screenB570600Rows07424_07680 :=
  screenB570600Block07424_07552.append screenB570600Block07552_07680

def screenB570600Rows07168_07680 : List CellEndpoint := screenB570600Rows07168_07424++screenB570600Rows07424_07680
theorem screenB570600Block07168_07680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07168 screenB570600Boundary07680 screenB570600Rows07168_07680 :=
  screenB570600Block07168_07424.append screenB570600Block07424_07680

def screenB570600Rows07680_07744 : List CellEndpoint := screenB570600Rows07680_07712++screenB570600Rows07712_07744
theorem screenB570600Block07680_07744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07680 screenB570600Boundary07744 screenB570600Rows07680_07744 :=
  screenB570600Block07680_07712.append screenB570600Block07712_07744

def screenB570600Rows07744_07808 : List CellEndpoint := screenB570600Rows07744_07776++screenB570600Rows07776_07808
theorem screenB570600Block07744_07808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07744 screenB570600Boundary07808 screenB570600Rows07744_07808 :=
  screenB570600Block07744_07776.append screenB570600Block07776_07808

def screenB570600Rows07680_07808 : List CellEndpoint := screenB570600Rows07680_07744++screenB570600Rows07744_07808
theorem screenB570600Block07680_07808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07680 screenB570600Boundary07808 screenB570600Rows07680_07808 :=
  screenB570600Block07680_07744.append screenB570600Block07744_07808

def screenB570600Rows07808_07872 : List CellEndpoint := screenB570600Rows07808_07840++screenB570600Rows07840_07872
theorem screenB570600Block07808_07872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07808 screenB570600Boundary07872 screenB570600Rows07808_07872 :=
  screenB570600Block07808_07840.append screenB570600Block07840_07872

def screenB570600Rows07872_07936 : List CellEndpoint := screenB570600Rows07872_07904++screenB570600Rows07904_07936
theorem screenB570600Block07872_07936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07872 screenB570600Boundary07936 screenB570600Rows07872_07936 :=
  screenB570600Block07872_07904.append screenB570600Block07904_07936

def screenB570600Rows07808_07936 : List CellEndpoint := screenB570600Rows07808_07872++screenB570600Rows07872_07936
theorem screenB570600Block07808_07936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07808 screenB570600Boundary07936 screenB570600Rows07808_07936 :=
  screenB570600Block07808_07872.append screenB570600Block07872_07936

def screenB570600Rows07680_07936 : List CellEndpoint := screenB570600Rows07680_07808++screenB570600Rows07808_07936
theorem screenB570600Block07680_07936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07680 screenB570600Boundary07936 screenB570600Rows07680_07936 :=
  screenB570600Block07680_07808.append screenB570600Block07808_07936

def screenB570600Rows07936_08000 : List CellEndpoint := screenB570600Rows07936_07968++screenB570600Rows07968_08000
theorem screenB570600Block07936_08000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07936 screenB570600Boundary08000 screenB570600Rows07936_08000 :=
  screenB570600Block07936_07968.append screenB570600Block07968_08000

def screenB570600Rows08000_08064 : List CellEndpoint := screenB570600Rows08000_08032++screenB570600Rows08032_08064
theorem screenB570600Block08000_08064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08000 screenB570600Boundary08064 screenB570600Rows08000_08064 :=
  screenB570600Block08000_08032.append screenB570600Block08032_08064

def screenB570600Rows07936_08064 : List CellEndpoint := screenB570600Rows07936_08000++screenB570600Rows08000_08064
theorem screenB570600Block07936_08064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07936 screenB570600Boundary08064 screenB570600Rows07936_08064 :=
  screenB570600Block07936_08000.append screenB570600Block08000_08064

def screenB570600Rows08064_08128 : List CellEndpoint := screenB570600Rows08064_08096++screenB570600Rows08096_08128
theorem screenB570600Block08064_08128 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08064 screenB570600Boundary08128 screenB570600Rows08064_08128 :=
  screenB570600Block08064_08096.append screenB570600Block08096_08128

def screenB570600Rows08128_08192 : List CellEndpoint := screenB570600Rows08128_08160++screenB570600Rows08160_08192
theorem screenB570600Block08128_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08128 screenB570600Boundary08192 screenB570600Rows08128_08192 :=
  screenB570600Block08128_08160.append screenB570600Block08160_08192

def screenB570600Rows08064_08192 : List CellEndpoint := screenB570600Rows08064_08128++screenB570600Rows08128_08192
theorem screenB570600Block08064_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary08064 screenB570600Boundary08192 screenB570600Rows08064_08192 :=
  screenB570600Block08064_08128.append screenB570600Block08128_08192

def screenB570600Rows07936_08192 : List CellEndpoint := screenB570600Rows07936_08064++screenB570600Rows08064_08192
theorem screenB570600Block07936_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07936 screenB570600Boundary08192 screenB570600Rows07936_08192 :=
  screenB570600Block07936_08064.append screenB570600Block08064_08192

def screenB570600Rows07680_08192 : List CellEndpoint := screenB570600Rows07680_07936++screenB570600Rows07936_08192
theorem screenB570600Block07680_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07680 screenB570600Boundary08192 screenB570600Rows07680_08192 :=
  screenB570600Block07680_07936.append screenB570600Block07936_08192

def screenB570600Rows07168_08192 : List CellEndpoint := screenB570600Rows07168_07680++screenB570600Rows07680_08192
theorem screenB570600Block07168_08192 : GridCertificateBlock screenB570600Parameters screenB570600Boundary07168 screenB570600Boundary08192 screenB570600Rows07168_08192 :=
  screenB570600Block07168_07680.append screenB570600Block07680_08192

end V8.RealModel.ScreenGrid
