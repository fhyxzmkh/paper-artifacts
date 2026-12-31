import V8Math.ScreenB585100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB585100Rows07168_07200 : List CellEndpoint := [
  ⟨3924420,4181525⟩,
  ⟨3924353,4181462⟩,
  ⟨3924286,4181398⟩,
  ⟨3924219,4181335⟩,
  ⟨3924151,4181272⟩,
  ⟨3924084,4181208⟩,
  ⟨3924017,4181145⟩,
  ⟨3923949,4181081⟩,
  ⟨3923882,4181018⟩,
  ⟨3923815,4180955⟩,
  ⟨3923748,4180891⟩,
  ⟨3923681,4180828⟩,
  ⟨3923613,4180765⟩,
  ⟨3923546,4180701⟩,
  ⟨3923479,4180638⟩,
  ⟨3923412,4180575⟩,
  ⟨3923345,4180511⟩,
  ⟨3923277,4180448⟩,
  ⟨3923210,4180385⟩,
  ⟨3923143,4180322⟩,
  ⟨3923076,4180258⟩,
  ⟨3923009,4180195⟩,
  ⟨3922942,4180132⟩,
  ⟨3922874,4180069⟩,
  ⟨3922807,4180005⟩,
  ⟨3922740,4179942⟩,
  ⟨3922673,4179879⟩,
  ⟨3922606,4179816⟩,
  ⟨3922539,4179752⟩,
  ⟨3922472,4179689⟩,
  ⟨3922405,4179626⟩,
  ⟨3922338,4179563⟩
]

theorem screenB585100Block07168_07200 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07168 screenB585100Boundary07200 screenB585100Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7168 screenB585100Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07200_07232 : List CellEndpoint := [
  ⟨3922271,4179500⟩,
  ⟨3922204,4179436⟩,
  ⟨3922137,4179373⟩,
  ⟨3922070,4179310⟩,
  ⟨3922003,4179247⟩,
  ⟨3921936,4179184⟩,
  ⟨3921869,4179121⟩,
  ⟨3921802,4179058⟩,
  ⟨3921735,4178994⟩,
  ⟨3921668,4178931⟩,
  ⟨3921601,4178868⟩,
  ⟨3921534,4178805⟩,
  ⟨3921467,4178742⟩,
  ⟨3921400,4178679⟩,
  ⟨3921333,4178616⟩,
  ⟨3921266,4178553⟩,
  ⟨3921199,4178490⟩,
  ⟨3921132,4178427⟩,
  ⟨3921065,4178364⟩,
  ⟨3920998,4178301⟩,
  ⟨3920932,4178238⟩,
  ⟨3920865,4178175⟩,
  ⟨3920798,4178112⟩,
  ⟨3920731,4178049⟩,
  ⟨3920664,4177986⟩,
  ⟨3920597,4177923⟩,
  ⟨3920530,4177860⟩,
  ⟨3920464,4177797⟩,
  ⟨3920397,4177734⟩,
  ⟨3920330,4177671⟩,
  ⟨3920263,4177608⟩,
  ⟨3920196,4177545⟩
]

theorem screenB585100Block07200_07232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07200 screenB585100Boundary07232 screenB585100Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7200 screenB585100Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07232_07264 : List CellEndpoint := [
  ⟨3920130,4177482⟩,
  ⟨3920063,4177419⟩,
  ⟨3919996,4177356⟩,
  ⟨3919929,4177293⟩,
  ⟨3919862,4177230⟩,
  ⟨3919796,4177168⟩,
  ⟨3919729,4177105⟩,
  ⟨3919662,4177042⟩,
  ⟨3919596,4176979⟩,
  ⟨3919529,4176916⟩,
  ⟨3919462,4176853⟩,
  ⟨3919395,4176790⟩,
  ⟨3919329,4176728⟩,
  ⟨3919262,4176665⟩,
  ⟨3919195,4176602⟩,
  ⟨3919129,4176539⟩,
  ⟨3919062,4176476⟩,
  ⟨3918995,4176414⟩,
  ⟨3918929,4176351⟩,
  ⟨3918862,4176288⟩,
  ⟨3918795,4176225⟩,
  ⟨3918729,4176162⟩,
  ⟨3918662,4176100⟩,
  ⟨3918596,4176037⟩,
  ⟨3918529,4175974⟩,
  ⟨3918462,4175911⟩,
  ⟨3918396,4175849⟩,
  ⟨3918329,4175786⟩,
  ⟨3918263,4175723⟩,
  ⟨3918196,4175661⟩,
  ⟨3918130,4175598⟩,
  ⟨3918063,4175535⟩
]

theorem screenB585100Block07232_07264 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07232 screenB585100Boundary07264 screenB585100Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7232 screenB585100Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07264_07296 : List CellEndpoint := [
  ⟨3917996,4175473⟩,
  ⟨3917930,4175410⟩,
  ⟨3917863,4175347⟩,
  ⟨3917797,4175285⟩,
  ⟨3917730,4175222⟩,
  ⟨3917664,4175159⟩,
  ⟨3917597,4175097⟩,
  ⟨3917531,4175034⟩,
  ⟨3917464,4174971⟩,
  ⟨3917398,4174909⟩,
  ⟨3917332,4174846⟩,
  ⟨3917265,4174784⟩,
  ⟨3917199,4174721⟩,
  ⟨3917132,4174658⟩,
  ⟨3917066,4174596⟩,
  ⟨3916999,4174533⟩,
  ⟨3916933,4174471⟩,
  ⟨3916867,4174408⟩,
  ⟨3916800,4174346⟩,
  ⟨3916734,4174283⟩,
  ⟨3916667,4174221⟩,
  ⟨3916601,4174158⟩,
  ⟨3916535,4174096⟩,
  ⟨3916468,4174033⟩,
  ⟨3916402,4173971⟩,
  ⟨3916336,4173908⟩,
  ⟨3916269,4173846⟩,
  ⟨3916203,4173783⟩,
  ⟨3916137,4173721⟩,
  ⟨3916070,4173658⟩,
  ⟨3916004,4173596⟩,
  ⟨3915938,4173533⟩
]

theorem screenB585100Block07264_07296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07264 screenB585100Boundary07296 screenB585100Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7264 screenB585100Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07296_07328 : List CellEndpoint := [
  ⟨3915872,4173471⟩,
  ⟨3915805,4173409⟩,
  ⟨3915739,4173346⟩,
  ⟨3915673,4173284⟩,
  ⟨3915607,4173221⟩,
  ⟨3915540,4173159⟩,
  ⟨3915474,4173097⟩,
  ⟨3915408,4173034⟩,
  ⟨3915342,4172972⟩,
  ⟨3915275,4172910⟩,
  ⟨3915209,4172847⟩,
  ⟨3915143,4172785⟩,
  ⟨3915077,4172722⟩,
  ⟨3915011,4172660⟩,
  ⟨3914944,4172598⟩,
  ⟨3914878,4172536⟩,
  ⟨3914812,4172473⟩,
  ⟨3914746,4172411⟩,
  ⟨3914680,4172349⟩,
  ⟨3914614,4172286⟩,
  ⟨3914548,4172224⟩,
  ⟨3914482,4172162⟩,
  ⟨3914415,4172100⟩,
  ⟨3914349,4172037⟩,
  ⟨3914283,4171975⟩,
  ⟨3914217,4171913⟩,
  ⟨3914151,4171851⟩,
  ⟨3914085,4171788⟩,
  ⟨3914019,4171726⟩,
  ⟨3913953,4171664⟩,
  ⟨3913887,4171602⟩,
  ⟨3913821,4171540⟩
]

theorem screenB585100Block07296_07328 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07296 screenB585100Boundary07328 screenB585100Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7296 screenB585100Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07328_07360 : List CellEndpoint := [
  ⟨3913755,4171477⟩,
  ⟨3913689,4171415⟩,
  ⟨3913623,4171353⟩,
  ⟨3913557,4171291⟩,
  ⟨3913491,4171229⟩,
  ⟨3913425,4171167⟩,
  ⟨3913359,4171104⟩,
  ⟨3913293,4171042⟩,
  ⟨3913227,4170980⟩,
  ⟨3913161,4170918⟩,
  ⟨3913095,4170856⟩,
  ⟨3913029,4170794⟩,
  ⟨3912963,4170732⟩,
  ⟨3912897,4170670⟩,
  ⟨3912831,4170608⟩,
  ⟨3912765,4170546⟩,
  ⟨3912700,4170483⟩,
  ⟨3912634,4170421⟩,
  ⟨3912568,4170359⟩,
  ⟨3912502,4170297⟩,
  ⟨3912436,4170235⟩,
  ⟨3912370,4170173⟩,
  ⟨3912304,4170111⟩,
  ⟨3912238,4170049⟩,
  ⟨3912173,4169987⟩,
  ⟨3912107,4169925⟩,
  ⟨3912041,4169863⟩,
  ⟨3911975,4169801⟩,
  ⟨3911909,4169739⟩,
  ⟨3911844,4169677⟩,
  ⟨3911778,4169615⟩,
  ⟨3911712,4169553⟩
]

theorem screenB585100Block07328_07360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07328 screenB585100Boundary07360 screenB585100Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7328 screenB585100Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07360_07392 : List CellEndpoint := [
  ⟨3911646,4169492⟩,
  ⟨3911580,4169430⟩,
  ⟨3911515,4169368⟩,
  ⟨3911449,4169306⟩,
  ⟨3911383,4169244⟩,
  ⟨3911317,4169182⟩,
  ⟨3911252,4169120⟩,
  ⟨3911186,4169058⟩,
  ⟨3911120,4168996⟩,
  ⟨3911055,4168934⟩,
  ⟨3910989,4168873⟩,
  ⟨3910923,4168811⟩,
  ⟨3910857,4168749⟩,
  ⟨3910792,4168687⟩,
  ⟨3910726,4168625⟩,
  ⟨3910660,4168563⟩,
  ⟨3910595,4168502⟩,
  ⟨3910529,4168440⟩,
  ⟨3910464,4168378⟩,
  ⟨3910398,4168316⟩,
  ⟨3910332,4168254⟩,
  ⟨3910267,4168193⟩,
  ⟨3910201,4168131⟩,
  ⟨3910135,4168069⟩,
  ⟨3910070,4168007⟩,
  ⟨3910004,4167946⟩,
  ⟨3909939,4167884⟩,
  ⟨3909873,4167822⟩,
  ⟨3909808,4167760⟩,
  ⟨3909742,4167699⟩,
  ⟨3909676,4167637⟩,
  ⟨3909611,4167575⟩
]

theorem screenB585100Block07360_07392 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07360 screenB585100Boundary07392 screenB585100Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7360 screenB585100Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07392_07424 : List CellEndpoint := [
  ⟨3909545,4167513⟩,
  ⟨3909480,4167452⟩,
  ⟨3909414,4167390⟩,
  ⟨3909349,4167328⟩,
  ⟨3909283,4167267⟩,
  ⟨3909218,4167205⟩,
  ⟨3909152,4167143⟩,
  ⟨3909087,4167082⟩,
  ⟨3909021,4167020⟩,
  ⟨3908956,4166959⟩,
  ⟨3908891,4166897⟩,
  ⟨3908825,4166835⟩,
  ⟨3908760,4166774⟩,
  ⟨3908694,4166712⟩,
  ⟨3908629,4166650⟩,
  ⟨3908563,4166589⟩,
  ⟨3908498,4166527⟩,
  ⟨3908433,4166466⟩,
  ⟨3908367,4166404⟩,
  ⟨3908302,4166343⟩,
  ⟨3908236,4166281⟩,
  ⟨3908171,4166220⟩,
  ⟨3908106,4166158⟩,
  ⟨3908040,4166096⟩,
  ⟨3907975,4166035⟩,
  ⟨3907910,4165973⟩,
  ⟨3907844,4165912⟩,
  ⟨3907779,4165850⟩,
  ⟨3907714,4165789⟩,
  ⟨3907648,4165727⟩,
  ⟨3907583,4165666⟩,
  ⟨3907518,4165605⟩
]

theorem screenB585100Block07392_07424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07392 screenB585100Boundary07424 screenB585100Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7392 screenB585100Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07424_07456 : List CellEndpoint := [
  ⟨3907453,4165543⟩,
  ⟨3907387,4165482⟩,
  ⟨3907322,4165420⟩,
  ⟨3907257,4165359⟩,
  ⟨3907192,4165297⟩,
  ⟨3907126,4165236⟩,
  ⟨3907061,4165174⟩,
  ⟨3906996,4165113⟩,
  ⟨3906931,4165052⟩,
  ⟨3906865,4164990⟩,
  ⟨3906800,4164929⟩,
  ⟨3906735,4164868⟩,
  ⟨3906670,4164806⟩,
  ⟨3906605,4164745⟩,
  ⟨3906539,4164683⟩,
  ⟨3906474,4164622⟩,
  ⟨3906409,4164561⟩,
  ⟨3906344,4164499⟩,
  ⟨3906279,4164438⟩,
  ⟨3906214,4164377⟩,
  ⟨3906149,4164315⟩,
  ⟨3906083,4164254⟩,
  ⟨3906018,4164193⟩,
  ⟨3905953,4164132⟩,
  ⟨3905888,4164070⟩,
  ⟨3905823,4164009⟩,
  ⟨3905758,4163948⟩,
  ⟨3905693,4163887⟩,
  ⟨3905628,4163825⟩,
  ⟨3905563,4163764⟩,
  ⟨3905498,4163703⟩,
  ⟨3905433,4163642⟩
]

theorem screenB585100Block07424_07456 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07424 screenB585100Boundary07456 screenB585100Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7424 screenB585100Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07456_07488 : List CellEndpoint := [
  ⟨3905368,4163580⟩,
  ⟨3905303,4163519⟩,
  ⟨3905238,4163458⟩,
  ⟨3905172,4163397⟩,
  ⟨3905107,4163336⟩,
  ⟨3905042,4163274⟩,
  ⟨3904977,4163213⟩,
  ⟨3904913,4163152⟩,
  ⟨3904848,4163091⟩,
  ⟨3904783,4163030⟩,
  ⟨3904718,4162969⟩,
  ⟨3904653,4162907⟩,
  ⟨3904588,4162846⟩,
  ⟨3904523,4162785⟩,
  ⟨3904458,4162724⟩,
  ⟨3904393,4162663⟩,
  ⟨3904328,4162602⟩,
  ⟨3904263,4162541⟩,
  ⟨3904198,4162480⟩,
  ⟨3904133,4162419⟩,
  ⟨3904068,4162357⟩,
  ⟨3904004,4162296⟩,
  ⟨3903939,4162235⟩,
  ⟨3903874,4162174⟩,
  ⟨3903809,4162113⟩,
  ⟨3903744,4162052⟩,
  ⟨3903679,4161991⟩,
  ⟨3903614,4161930⟩,
  ⟨3903550,4161869⟩,
  ⟨3903485,4161808⟩,
  ⟨3903420,4161747⟩,
  ⟨3903355,4161686⟩
]

theorem screenB585100Block07456_07488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07456 screenB585100Boundary07488 screenB585100Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7456 screenB585100Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07488_07520 : List CellEndpoint := [
  ⟨3903290,4161625⟩,
  ⟨3903226,4161564⟩,
  ⟨3903161,4161503⟩,
  ⟨3903096,4161442⟩,
  ⟨3903031,4161381⟩,
  ⟨3902966,4161320⟩,
  ⟨3902902,4161259⟩,
  ⟨3902837,4161198⟩,
  ⟨3902772,4161138⟩,
  ⟨3902708,4161077⟩,
  ⟨3902643,4161016⟩,
  ⟨3902578,4160955⟩,
  ⟨3902513,4160894⟩,
  ⟨3902449,4160833⟩,
  ⟨3902384,4160772⟩,
  ⟨3902319,4160711⟩,
  ⟨3902255,4160650⟩,
  ⟨3902190,4160590⟩,
  ⟨3902125,4160529⟩,
  ⟨3902061,4160468⟩,
  ⟨3901996,4160407⟩,
  ⟨3901931,4160346⟩,
  ⟨3901867,4160285⟩,
  ⟨3901802,4160225⟩,
  ⟨3901737,4160164⟩,
  ⟨3901673,4160103⟩,
  ⟨3901608,4160042⟩,
  ⟨3901544,4159981⟩,
  ⟨3901479,4159921⟩,
  ⟨3901415,4159860⟩,
  ⟨3901350,4159799⟩,
  ⟨3901285,4159738⟩
]

theorem screenB585100Block07488_07520 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07488 screenB585100Boundary07520 screenB585100Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7488 screenB585100Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07520_07552 : List CellEndpoint := [
  ⟨3901221,4159677⟩,
  ⟨3901156,4159617⟩,
  ⟨3901092,4159556⟩,
  ⟨3901027,4159495⟩,
  ⟨3900963,4159435⟩,
  ⟨3900898,4159374⟩,
  ⟨3900834,4159313⟩,
  ⟨3900769,4159252⟩,
  ⟨3900705,4159192⟩,
  ⟨3900640,4159131⟩,
  ⟨3900576,4159070⟩,
  ⟨3900511,4159010⟩,
  ⟨3900447,4158949⟩,
  ⟨3900382,4158888⟩,
  ⟨3900318,4158828⟩,
  ⟨3900253,4158767⟩,
  ⟨3900189,4158706⟩,
  ⟨3900125,4158646⟩,
  ⟨3900060,4158585⟩,
  ⟨3899996,4158525⟩,
  ⟨3899931,4158464⟩,
  ⟨3899867,4158403⟩,
  ⟨3899802,4158343⟩,
  ⟨3899738,4158282⟩,
  ⟨3899674,4158222⟩,
  ⟨3899609,4158161⟩,
  ⟨3899545,4158101⟩,
  ⟨3899481,4158040⟩,
  ⟨3899416,4157979⟩,
  ⟨3899352,4157919⟩,
  ⟨3899288,4157858⟩,
  ⟨3899223,4157798⟩
]

theorem screenB585100Block07520_07552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07520 screenB585100Boundary07552 screenB585100Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7520 screenB585100Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07552_07584 : List CellEndpoint := [
  ⟨3899159,4157737⟩,
  ⟨3899095,4157677⟩,
  ⟨3899030,4157616⟩,
  ⟨3898966,4157556⟩,
  ⟨3898902,4157495⟩,
  ⟨3898837,4157435⟩,
  ⟨3898773,4157374⟩,
  ⟨3898709,4157314⟩,
  ⟨3898645,4157253⟩,
  ⟨3898580,4157193⟩,
  ⟨3898516,4157132⟩,
  ⟨3898452,4157072⟩,
  ⟨3898388,4157012⟩,
  ⟨3898323,4156951⟩,
  ⟨3898259,4156891⟩,
  ⟨3898195,4156830⟩,
  ⟨3898131,4156770⟩,
  ⟨3898067,4156710⟩,
  ⟨3898002,4156649⟩,
  ⟨3897938,4156589⟩,
  ⟨3897874,4156528⟩,
  ⟨3897810,4156468⟩,
  ⟨3897746,4156408⟩,
  ⟨3897682,4156347⟩,
  ⟨3897617,4156287⟩,
  ⟨3897553,4156227⟩,
  ⟨3897489,4156166⟩,
  ⟨3897425,4156106⟩,
  ⟨3897361,4156046⟩,
  ⟨3897297,4155985⟩,
  ⟨3897233,4155925⟩,
  ⟨3897169,4155865⟩
]

theorem screenB585100Block07552_07584 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07552 screenB585100Boundary07584 screenB585100Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7552 screenB585100Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07584_07616 : List CellEndpoint := [
  ⟨3897105,4155804⟩,
  ⟨3897040,4155744⟩,
  ⟨3896976,4155684⟩,
  ⟨3896912,4155624⟩,
  ⟨3896848,4155563⟩,
  ⟨3896784,4155503⟩,
  ⟨3896720,4155443⟩,
  ⟨3896656,4155383⟩,
  ⟨3896592,4155322⟩,
  ⟨3896528,4155262⟩,
  ⟨3896464,4155202⟩,
  ⟨3896400,4155142⟩,
  ⟨3896336,4155082⟩,
  ⟨3896272,4155021⟩,
  ⟨3896208,4154961⟩,
  ⟨3896144,4154901⟩,
  ⟨3896080,4154841⟩,
  ⟨3896016,4154781⟩,
  ⟨3895952,4154720⟩,
  ⟨3895888,4154660⟩,
  ⟨3895824,4154600⟩,
  ⟨3895761,4154540⟩,
  ⟨3895697,4154480⟩,
  ⟨3895633,4154420⟩,
  ⟨3895569,4154360⟩,
  ⟨3895505,4154300⟩,
  ⟨3895441,4154239⟩,
  ⟨3895377,4154179⟩,
  ⟨3895313,4154119⟩,
  ⟨3895249,4154059⟩,
  ⟨3895185,4153999⟩,
  ⟨3895122,4153939⟩
]

theorem screenB585100Block07584_07616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07584 screenB585100Boundary07616 screenB585100Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7584 screenB585100Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07616_07648 : List CellEndpoint := [
  ⟨3895058,4153879⟩,
  ⟨3894994,4153819⟩,
  ⟨3894930,4153759⟩,
  ⟨3894866,4153699⟩,
  ⟨3894802,4153639⟩,
  ⟨3894739,4153579⟩,
  ⟨3894675,4153519⟩,
  ⟨3894611,4153459⟩,
  ⟨3894547,4153399⟩,
  ⟨3894483,4153339⟩,
  ⟨3894420,4153279⟩,
  ⟨3894356,4153219⟩,
  ⟨3894292,4153159⟩,
  ⟨3894228,4153099⟩,
  ⟨3894165,4153039⟩,
  ⟨3894101,4152979⟩,
  ⟨3894037,4152919⟩,
  ⟨3893973,4152859⟩,
  ⟨3893910,4152799⟩,
  ⟨3893846,4152739⟩,
  ⟨3893782,4152679⟩,
  ⟨3893719,4152619⟩,
  ⟨3893655,4152559⟩,
  ⟨3893591,4152499⟩,
  ⟨3893528,4152440⟩,
  ⟨3893464,4152380⟩,
  ⟨3893400,4152320⟩,
  ⟨3893337,4152260⟩,
  ⟨3893273,4152200⟩,
  ⟨3893209,4152140⟩,
  ⟨3893146,4152080⟩,
  ⟨3893082,4152021⟩
]

theorem screenB585100Block07616_07648 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07616 screenB585100Boundary07648 screenB585100Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7616 screenB585100Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07648_07680 : List CellEndpoint := [
  ⟨3893018,4151961⟩,
  ⟨3892955,4151901⟩,
  ⟨3892891,4151841⟩,
  ⟨3892828,4151781⟩,
  ⟨3892764,4151721⟩,
  ⟨3892700,4151662⟩,
  ⟨3892637,4151602⟩,
  ⟨3892573,4151542⟩,
  ⟨3892510,4151482⟩,
  ⟨3892446,4151422⟩,
  ⟨3892383,4151363⟩,
  ⟨3892319,4151303⟩,
  ⟨3892256,4151243⟩,
  ⟨3892192,4151183⟩,
  ⟨3892129,4151124⟩,
  ⟨3892065,4151064⟩,
  ⟨3892002,4151004⟩,
  ⟨3891938,4150945⟩,
  ⟨3891875,4150885⟩,
  ⟨3891811,4150825⟩,
  ⟨3891748,4150765⟩,
  ⟨3891684,4150706⟩,
  ⟨3891621,4150646⟩,
  ⟨3891557,4150586⟩,
  ⟨3891494,4150527⟩,
  ⟨3891430,4150467⟩,
  ⟨3891367,4150407⟩,
  ⟨3891303,4150348⟩,
  ⟨3891240,4150288⟩,
  ⟨3891177,4150229⟩,
  ⟨3891113,4150169⟩,
  ⟨3891050,4150109⟩
]

theorem screenB585100Block07648_07680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07648 screenB585100Boundary07680 screenB585100Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7648 screenB585100Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07680_07712 : List CellEndpoint := [
  ⟨3890986,4150050⟩,
  ⟨3890923,4149990⟩,
  ⟨3890860,4149930⟩,
  ⟨3890796,4149871⟩,
  ⟨3890733,4149811⟩,
  ⟨3890670,4149752⟩,
  ⟨3890606,4149692⟩,
  ⟨3890543,4149633⟩,
  ⟨3890480,4149573⟩,
  ⟨3890416,4149513⟩,
  ⟨3890353,4149454⟩,
  ⟨3890290,4149394⟩,
  ⟨3890226,4149335⟩,
  ⟨3890163,4149275⟩,
  ⟨3890100,4149216⟩,
  ⟨3890036,4149156⟩,
  ⟨3889973,4149097⟩,
  ⟨3889910,4149037⟩,
  ⟨3889847,4148978⟩,
  ⟨3889783,4148918⟩,
  ⟨3889720,4148859⟩,
  ⟨3889657,4148799⟩,
  ⟨3889594,4148740⟩,
  ⟨3889530,4148681⟩,
  ⟨3889467,4148621⟩,
  ⟨3889404,4148562⟩,
  ⟨3889341,4148502⟩,
  ⟨3889278,4148443⟩,
  ⟨3889214,4148383⟩,
  ⟨3889151,4148324⟩,
  ⟨3889088,4148265⟩,
  ⟨3889025,4148205⟩
]

theorem screenB585100Block07680_07712 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07680 screenB585100Boundary07712 screenB585100Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7680 screenB585100Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07712_07744 : List CellEndpoint := [
  ⟨3888962,4148146⟩,
  ⟨3888899,4148086⟩,
  ⟨3888835,4148027⟩,
  ⟨3888772,4147968⟩,
  ⟨3888709,4147908⟩,
  ⟨3888646,4147849⟩,
  ⟨3888583,4147790⟩,
  ⟨3888520,4147730⟩,
  ⟨3888457,4147671⟩,
  ⟨3888394,4147612⟩,
  ⟨3888330,4147552⟩,
  ⟨3888267,4147493⟩,
  ⟨3888204,4147434⟩,
  ⟨3888141,4147374⟩,
  ⟨3888078,4147315⟩,
  ⟨3888015,4147256⟩,
  ⟨3887952,4147197⟩,
  ⟨3887889,4147137⟩,
  ⟨3887826,4147078⟩,
  ⟨3887763,4147019⟩,
  ⟨3887700,4146959⟩,
  ⟨3887637,4146900⟩,
  ⟨3887574,4146841⟩,
  ⟨3887511,4146782⟩,
  ⟨3887448,4146723⟩,
  ⟨3887385,4146663⟩,
  ⟨3887322,4146604⟩,
  ⟨3887259,4146545⟩,
  ⟨3887196,4146486⟩,
  ⟨3887133,4146427⟩,
  ⟨3887070,4146367⟩,
  ⟨3887007,4146308⟩
]

theorem screenB585100Block07712_07744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07712 screenB585100Boundary07744 screenB585100Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7712 screenB585100Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07744_07776 : List CellEndpoint := [
  ⟨3886944,4146249⟩,
  ⟨3886881,4146190⟩,
  ⟨3886818,4146131⟩,
  ⟨3886755,4146072⟩,
  ⟨3886693,4146012⟩,
  ⟨3886630,4145953⟩,
  ⟨3886567,4145894⟩,
  ⟨3886504,4145835⟩,
  ⟨3886441,4145776⟩,
  ⟨3886378,4145717⟩,
  ⟨3886315,4145658⟩,
  ⟨3886252,4145599⟩,
  ⟨3886190,4145540⟩,
  ⟨3886127,4145480⟩,
  ⟨3886064,4145421⟩,
  ⟨3886001,4145362⟩,
  ⟨3885938,4145303⟩,
  ⟨3885875,4145244⟩,
  ⟨3885813,4145185⟩,
  ⟨3885750,4145126⟩,
  ⟨3885687,4145067⟩,
  ⟨3885624,4145008⟩,
  ⟨3885561,4144949⟩,
  ⟨3885499,4144890⟩,
  ⟨3885436,4144831⟩,
  ⟨3885373,4144772⟩,
  ⟨3885310,4144713⟩,
  ⟨3885248,4144654⟩,
  ⟨3885185,4144595⟩,
  ⟨3885122,4144536⟩,
  ⟨3885060,4144477⟩,
  ⟨3884997,4144418⟩
]

theorem screenB585100Block07744_07776 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07744 screenB585100Boundary07776 screenB585100Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7744 screenB585100Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07776_07808 : List CellEndpoint := [
  ⟨3884934,4144359⟩,
  ⟨3884871,4144300⟩,
  ⟨3884809,4144241⟩,
  ⟨3884746,4144182⟩,
  ⟨3884683,4144124⟩,
  ⟨3884621,4144065⟩,
  ⟨3884558,4144006⟩,
  ⟨3884495,4143947⟩,
  ⟨3884433,4143888⟩,
  ⟨3884370,4143829⟩,
  ⟨3884307,4143770⟩,
  ⟨3884245,4143711⟩,
  ⟨3884182,4143652⟩,
  ⟨3884119,4143594⟩,
  ⟨3884057,4143535⟩,
  ⟨3883994,4143476⟩,
  ⟨3883932,4143417⟩,
  ⟨3883869,4143358⟩,
  ⟨3883806,4143299⟩,
  ⟨3883744,4143241⟩,
  ⟨3883681,4143182⟩,
  ⟨3883619,4143123⟩,
  ⟨3883556,4143064⟩,
  ⟨3883494,4143005⟩,
  ⟨3883431,4142947⟩,
  ⟨3883369,4142888⟩,
  ⟨3883306,4142829⟩,
  ⟨3883243,4142770⟩,
  ⟨3883181,4142711⟩,
  ⟨3883118,4142653⟩,
  ⟨3883056,4142594⟩,
  ⟨3882993,4142535⟩
]

theorem screenB585100Block07776_07808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07776 screenB585100Boundary07808 screenB585100Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7776 screenB585100Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07808_07840 : List CellEndpoint := [
  ⟨3882931,4142477⟩,
  ⟨3882868,4142418⟩,
  ⟨3882806,4142359⟩,
  ⟨3882743,4142300⟩,
  ⟨3882681,4142242⟩,
  ⟨3882619,4142183⟩,
  ⟨3882556,4142124⟩,
  ⟨3882494,4142066⟩,
  ⟨3882431,4142007⟩,
  ⟨3882369,4141948⟩,
  ⟨3882306,4141890⟩,
  ⟨3882244,4141831⟩,
  ⟨3882182,4141772⟩,
  ⟨3882119,4141714⟩,
  ⟨3882057,4141655⟩,
  ⟨3881994,4141596⟩,
  ⟨3881932,4141538⟩,
  ⟨3881870,4141479⟩,
  ⟨3881807,4141420⟩,
  ⟨3881745,4141362⟩,
  ⟨3881683,4141303⟩,
  ⟨3881620,4141245⟩,
  ⟨3881558,4141186⟩,
  ⟨3881496,4141128⟩,
  ⟨3881433,4141069⟩,
  ⟨3881371,4141010⟩,
  ⟨3881309,4140952⟩,
  ⟨3881246,4140893⟩,
  ⟨3881184,4140835⟩,
  ⟨3881122,4140776⟩,
  ⟨3881059,4140718⟩,
  ⟨3880997,4140659⟩
]

theorem screenB585100Block07808_07840 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07808 screenB585100Boundary07840 screenB585100Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7808 screenB585100Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07840_07872 : List CellEndpoint := [
  ⟨3880935,4140601⟩,
  ⟨3880873,4140542⟩,
  ⟨3880810,4140484⟩,
  ⟨3880748,4140425⟩,
  ⟨3880686,4140367⟩,
  ⟨3880624,4140308⟩,
  ⟨3880561,4140250⟩,
  ⟨3880499,4140191⟩,
  ⟨3880437,4140133⟩,
  ⟨3880375,4140074⟩,
  ⟨3880313,4140016⟩,
  ⟨3880250,4139957⟩,
  ⟨3880188,4139899⟩,
  ⟨3880126,4139841⟩,
  ⟨3880064,4139782⟩,
  ⟨3880002,4139724⟩,
  ⟨3879939,4139665⟩,
  ⟨3879877,4139607⟩,
  ⟨3879815,4139549⟩,
  ⟨3879753,4139490⟩,
  ⟨3879691,4139432⟩,
  ⟨3879629,4139373⟩,
  ⟨3879567,4139315⟩,
  ⟨3879505,4139257⟩,
  ⟨3879442,4139198⟩,
  ⟨3879380,4139140⟩,
  ⟨3879318,4139082⟩,
  ⟨3879256,4139023⟩,
  ⟨3879194,4138965⟩,
  ⟨3879132,4138907⟩,
  ⟨3879070,4138848⟩,
  ⟨3879008,4138790⟩
]

theorem screenB585100Block07840_07872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07840 screenB585100Boundary07872 screenB585100Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7840 screenB585100Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07872_07904 : List CellEndpoint := [
  ⟨3878946,4138732⟩,
  ⟨3878884,4138673⟩,
  ⟨3878822,4138615⟩,
  ⟨3878760,4138557⟩,
  ⟨3878698,4138499⟩,
  ⟨3878636,4138440⟩,
  ⟨3878574,4138382⟩,
  ⟨3878512,4138324⟩,
  ⟨3878450,4138266⟩,
  ⟨3878388,4138207⟩,
  ⟨3878326,4138149⟩,
  ⟨3878264,4138091⟩,
  ⟨3878202,4138033⟩,
  ⟨3878140,4137974⟩,
  ⟨3878078,4137916⟩,
  ⟨3878016,4137858⟩,
  ⟨3877954,4137800⟩,
  ⟨3877892,4137742⟩,
  ⟨3877830,4137683⟩,
  ⟨3877768,4137625⟩,
  ⟨3877706,4137567⟩,
  ⟨3877644,4137509⟩,
  ⟨3877582,4137451⟩,
  ⟨3877521,4137393⟩,
  ⟨3877459,4137334⟩,
  ⟨3877397,4137276⟩,
  ⟨3877335,4137218⟩,
  ⟨3877273,4137160⟩,
  ⟨3877211,4137102⟩,
  ⟨3877149,4137044⟩,
  ⟨3877087,4136986⟩,
  ⟨3877026,4136928⟩
]

theorem screenB585100Block07872_07904 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07872 screenB585100Boundary07904 screenB585100Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7872 screenB585100Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07904_07936 : List CellEndpoint := [
  ⟨3876964,4136870⟩,
  ⟨3876902,4136811⟩,
  ⟨3876840,4136753⟩,
  ⟨3876778,4136695⟩,
  ⟨3876717,4136637⟩,
  ⟨3876655,4136579⟩,
  ⟨3876593,4136521⟩,
  ⟨3876531,4136463⟩,
  ⟨3876469,4136405⟩,
  ⟨3876408,4136347⟩,
  ⟨3876346,4136289⟩,
  ⟨3876284,4136231⟩,
  ⟨3876222,4136173⟩,
  ⟨3876161,4136115⟩,
  ⟨3876099,4136057⟩,
  ⟨3876037,4135999⟩,
  ⟨3875975,4135941⟩,
  ⟨3875914,4135883⟩,
  ⟨3875852,4135825⟩,
  ⟨3875790,4135767⟩,
  ⟨3875729,4135709⟩,
  ⟨3875667,4135651⟩,
  ⟨3875605,4135593⟩,
  ⟨3875543,4135535⟩,
  ⟨3875482,4135477⟩,
  ⟨3875420,4135419⟩,
  ⟨3875358,4135362⟩,
  ⟨3875297,4135304⟩,
  ⟨3875235,4135246⟩,
  ⟨3875174,4135188⟩,
  ⟨3875112,4135130⟩,
  ⟨3875050,4135072⟩
]

theorem screenB585100Block07904_07936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07904 screenB585100Boundary07936 screenB585100Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7904 screenB585100Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07936_07968 : List CellEndpoint := [
  ⟨3874989,4135014⟩,
  ⟨3874927,4134956⟩,
  ⟨3874865,4134898⟩,
  ⟨3874804,4134841⟩,
  ⟨3874742,4134783⟩,
  ⟨3874681,4134725⟩,
  ⟨3874619,4134667⟩,
  ⟨3874558,4134609⟩,
  ⟨3874496,4134551⟩,
  ⟨3874434,4134494⟩,
  ⟨3874373,4134436⟩,
  ⟨3874311,4134378⟩,
  ⟨3874250,4134320⟩,
  ⟨3874188,4134262⟩,
  ⟨3874127,4134205⟩,
  ⟨3874065,4134147⟩,
  ⟨3874004,4134089⟩,
  ⟨3873942,4134031⟩,
  ⟨3873881,4133974⟩,
  ⟨3873819,4133916⟩,
  ⟨3873758,4133858⟩,
  ⟨3873696,4133800⟩,
  ⟨3873635,4133743⟩,
  ⟨3873573,4133685⟩,
  ⟨3873512,4133627⟩,
  ⟨3873450,4133569⟩,
  ⟨3873389,4133512⟩,
  ⟨3873327,4133454⟩,
  ⟨3873266,4133396⟩,
  ⟨3873205,4133339⟩,
  ⟨3873143,4133281⟩,
  ⟨3873082,4133223⟩
]

theorem screenB585100Block07936_07968 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07936 screenB585100Boundary07968 screenB585100Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7936 screenB585100Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07968_08000 : List CellEndpoint := [
  ⟨3873020,4133166⟩,
  ⟨3872959,4133108⟩,
  ⟨3872898,4133050⟩,
  ⟨3872836,4132993⟩,
  ⟨3872775,4132935⟩,
  ⟨3872713,4132877⟩,
  ⟨3872652,4132820⟩,
  ⟨3872591,4132762⟩,
  ⟨3872529,4132704⟩,
  ⟨3872468,4132647⟩,
  ⟨3872407,4132589⟩,
  ⟨3872345,4132532⟩,
  ⟨3872284,4132474⟩,
  ⟨3872223,4132416⟩,
  ⟨3872161,4132359⟩,
  ⟨3872100,4132301⟩,
  ⟨3872039,4132244⟩,
  ⟨3871977,4132186⟩,
  ⟨3871916,4132129⟩,
  ⟨3871855,4132071⟩,
  ⟨3871794,4132014⟩,
  ⟨3871732,4131956⟩,
  ⟨3871671,4131898⟩,
  ⟨3871610,4131841⟩,
  ⟨3871549,4131783⟩,
  ⟨3871487,4131726⟩,
  ⟨3871426,4131668⟩,
  ⟨3871365,4131611⟩,
  ⟨3871304,4131553⟩,
  ⟨3871242,4131496⟩,
  ⟨3871181,4131438⟩,
  ⟨3871120,4131381⟩
]

theorem screenB585100Block07968_08000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07968 screenB585100Boundary08000 screenB585100Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 7968 screenB585100Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08000_08032 : List CellEndpoint := [
  ⟨3871059,4131324⟩,
  ⟨3870998,4131266⟩,
  ⟨3870936,4131209⟩,
  ⟨3870875,4131151⟩,
  ⟨3870814,4131094⟩,
  ⟨3870753,4131036⟩,
  ⟨3870692,4130979⟩,
  ⟨3870631,4130921⟩,
  ⟨3870570,4130864⟩,
  ⟨3870508,4130807⟩,
  ⟨3870447,4130749⟩,
  ⟨3870386,4130692⟩,
  ⟨3870325,4130635⟩,
  ⟨3870264,4130577⟩,
  ⟨3870203,4130520⟩,
  ⟨3870142,4130462⟩,
  ⟨3870081,4130405⟩,
  ⟨3870019,4130348⟩,
  ⟨3869958,4130290⟩,
  ⟨3869897,4130233⟩,
  ⟨3869836,4130176⟩,
  ⟨3869775,4130118⟩,
  ⟨3869714,4130061⟩,
  ⟨3869653,4130004⟩,
  ⟨3869592,4129946⟩,
  ⟨3869531,4129889⟩,
  ⟨3869470,4129832⟩,
  ⟨3869409,4129775⟩,
  ⟨3869348,4129717⟩,
  ⟨3869287,4129660⟩,
  ⟨3869226,4129603⟩,
  ⟨3869165,4129545⟩
]

theorem screenB585100Block08000_08032 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08000 screenB585100Boundary08032 screenB585100Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8000 screenB585100Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08032_08064 : List CellEndpoint := [
  ⟨3869104,4129488⟩,
  ⟨3869043,4129431⟩,
  ⟨3868982,4129374⟩,
  ⟨3868921,4129316⟩,
  ⟨3868860,4129259⟩,
  ⟨3868799,4129202⟩,
  ⟨3868738,4129145⟩,
  ⟨3868677,4129088⟩,
  ⟨3868616,4129030⟩,
  ⟨3868555,4128973⟩,
  ⟨3868495,4128916⟩,
  ⟨3868434,4128859⟩,
  ⟨3868373,4128802⟩,
  ⟨3868312,4128744⟩,
  ⟨3868251,4128687⟩,
  ⟨3868190,4128630⟩,
  ⟨3868129,4128573⟩,
  ⟨3868068,4128516⟩,
  ⟨3868007,4128459⟩,
  ⟨3867947,4128402⟩,
  ⟨3867886,4128344⟩,
  ⟨3867825,4128287⟩,
  ⟨3867764,4128230⟩,
  ⟨3867703,4128173⟩,
  ⟨3867642,4128116⟩,
  ⟨3867582,4128059⟩,
  ⟨3867521,4128002⟩,
  ⟨3867460,4127945⟩,
  ⟨3867399,4127888⟩,
  ⟨3867338,4127831⟩,
  ⟨3867277,4127773⟩,
  ⟨3867217,4127716⟩
]

theorem screenB585100Block08032_08064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08032 screenB585100Boundary08064 screenB585100Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8032 screenB585100Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08064_08096 : List CellEndpoint := [
  ⟨3867156,4127659⟩,
  ⟨3867095,4127602⟩,
  ⟨3867034,4127545⟩,
  ⟨3866974,4127488⟩,
  ⟨3866913,4127431⟩,
  ⟨3866852,4127374⟩,
  ⟨3866791,4127317⟩,
  ⟨3866731,4127260⟩,
  ⟨3866670,4127203⟩,
  ⟨3866609,4127146⟩,
  ⟨3866549,4127089⟩,
  ⟨3866488,4127032⟩,
  ⟨3866427,4126975⟩,
  ⟨3866366,4126918⟩,
  ⟨3866306,4126861⟩,
  ⟨3866245,4126804⟩,
  ⟨3866184,4126747⟩,
  ⟨3866124,4126690⟩,
  ⟨3866063,4126634⟩,
  ⟨3866002,4126577⟩,
  ⟨3865942,4126520⟩,
  ⟨3865881,4126463⟩,
  ⟨3865821,4126406⟩,
  ⟨3865760,4126349⟩,
  ⟨3865699,4126292⟩,
  ⟨3865639,4126235⟩,
  ⟨3865578,4126178⟩,
  ⟨3865517,4126121⟩,
  ⟨3865457,4126064⟩,
  ⟨3865396,4126008⟩,
  ⟨3865336,4125951⟩,
  ⟨3865275,4125894⟩
]

theorem screenB585100Block08064_08096 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08064 screenB585100Boundary08096 screenB585100Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8064 screenB585100Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08096_08128 : List CellEndpoint := [
  ⟨3865215,4125837⟩,
  ⟨3865154,4125780⟩,
  ⟨3865093,4125723⟩,
  ⟨3865033,4125667⟩,
  ⟨3864972,4125610⟩,
  ⟨3864912,4125553⟩,
  ⟨3864851,4125496⟩,
  ⟨3864791,4125439⟩,
  ⟨3864730,4125382⟩,
  ⟨3864670,4125326⟩,
  ⟨3864609,4125269⟩,
  ⟨3864549,4125212⟩,
  ⟨3864488,4125155⟩,
  ⟨3864428,4125099⟩,
  ⟨3864367,4125042⟩,
  ⟨3864307,4124985⟩,
  ⟨3864246,4124928⟩,
  ⟨3864186,4124872⟩,
  ⟨3864125,4124815⟩,
  ⟨3864065,4124758⟩,
  ⟨3864004,4124701⟩,
  ⟨3863944,4124645⟩,
  ⟨3863884,4124588⟩,
  ⟨3863823,4124531⟩,
  ⟨3863763,4124475⟩,
  ⟨3863702,4124418⟩,
  ⟨3863642,4124361⟩,
  ⟨3863581,4124304⟩,
  ⟨3863521,4124248⟩,
  ⟨3863461,4124191⟩,
  ⟨3863400,4124134⟩,
  ⟨3863340,4124078⟩
]

theorem screenB585100Block08096_08128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08096 screenB585100Boundary08128 screenB585100Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8096 screenB585100Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08128_08160 : List CellEndpoint := [
  ⟨3863280,4124021⟩,
  ⟨3863219,4123965⟩,
  ⟨3863159,4123908⟩,
  ⟨3863098,4123851⟩,
  ⟨3863038,4123795⟩,
  ⟨3862978,4123738⟩,
  ⟨3862917,4123681⟩,
  ⟨3862857,4123625⟩,
  ⟨3862797,4123568⟩,
  ⟨3862736,4123512⟩,
  ⟨3862676,4123455⟩,
  ⟨3862616,4123398⟩,
  ⟨3862556,4123342⟩,
  ⟨3862495,4123285⟩,
  ⟨3862435,4123229⟩,
  ⟨3862375,4123172⟩,
  ⟨3862314,4123116⟩,
  ⟨3862254,4123059⟩,
  ⟨3862194,4123003⟩,
  ⟨3862134,4122946⟩,
  ⟨3862074,4122890⟩,
  ⟨3862013,4122833⟩,
  ⟨3861953,4122777⟩,
  ⟨3861893,4122720⟩,
  ⟨3861833,4122664⟩,
  ⟨3861772,4122607⟩,
  ⟨3861712,4122551⟩,
  ⟨3861652,4122494⟩,
  ⟨3861592,4122438⟩,
  ⟨3861532,4122381⟩,
  ⟨3861471,4122325⟩,
  ⟨3861411,4122268⟩
]

theorem screenB585100Block08128_08160 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08128 screenB585100Boundary08160 screenB585100Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8128 screenB585100Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows08160_08192 : List CellEndpoint := [
  ⟨3861351,4122212⟩,
  ⟨3861291,4122155⟩,
  ⟨3861231,4122099⟩,
  ⟨3861171,4122042⟩,
  ⟨3861111,4121986⟩,
  ⟨3861050,4121930⟩,
  ⟨3860990,4121873⟩,
  ⟨3860930,4121817⟩,
  ⟨3860870,4121760⟩,
  ⟨3860810,4121704⟩,
  ⟨3860750,4121648⟩,
  ⟨3860690,4121591⟩,
  ⟨3860630,4121535⟩,
  ⟨3860570,4121479⟩,
  ⟨3860510,4121422⟩,
  ⟨3860449,4121366⟩,
  ⟨3860389,4121309⟩,
  ⟨3860329,4121253⟩,
  ⟨3860269,4121197⟩,
  ⟨3860209,4121140⟩,
  ⟨3860149,4121084⟩,
  ⟨3860089,4121028⟩,
  ⟨3860029,4120971⟩,
  ⟨3859969,4120915⟩,
  ⟨3859909,4120859⟩,
  ⟨3859849,4120803⟩,
  ⟨3859789,4120746⟩,
  ⟨3859729,4120690⟩,
  ⟨3859669,4120634⟩,
  ⟨3859609,4120577⟩,
  ⟨3859549,4120521⟩,
  ⟨3859489,4120465⟩
]

theorem screenB585100Block08160_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08160 screenB585100Boundary08192 screenB585100Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 479000 200 184 2200000 8160 screenB585100Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB585100Rows07168_07232 : List CellEndpoint := screenB585100Rows07168_07200++screenB585100Rows07200_07232
theorem screenB585100Block07168_07232 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07168 screenB585100Boundary07232 screenB585100Rows07168_07232 :=
  screenB585100Block07168_07200.append screenB585100Block07200_07232

def screenB585100Rows07232_07296 : List CellEndpoint := screenB585100Rows07232_07264++screenB585100Rows07264_07296
theorem screenB585100Block07232_07296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07232 screenB585100Boundary07296 screenB585100Rows07232_07296 :=
  screenB585100Block07232_07264.append screenB585100Block07264_07296

def screenB585100Rows07168_07296 : List CellEndpoint := screenB585100Rows07168_07232++screenB585100Rows07232_07296
theorem screenB585100Block07168_07296 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07168 screenB585100Boundary07296 screenB585100Rows07168_07296 :=
  screenB585100Block07168_07232.append screenB585100Block07232_07296

def screenB585100Rows07296_07360 : List CellEndpoint := screenB585100Rows07296_07328++screenB585100Rows07328_07360
theorem screenB585100Block07296_07360 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07296 screenB585100Boundary07360 screenB585100Rows07296_07360 :=
  screenB585100Block07296_07328.append screenB585100Block07328_07360

def screenB585100Rows07360_07424 : List CellEndpoint := screenB585100Rows07360_07392++screenB585100Rows07392_07424
theorem screenB585100Block07360_07424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07360 screenB585100Boundary07424 screenB585100Rows07360_07424 :=
  screenB585100Block07360_07392.append screenB585100Block07392_07424

def screenB585100Rows07296_07424 : List CellEndpoint := screenB585100Rows07296_07360++screenB585100Rows07360_07424
theorem screenB585100Block07296_07424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07296 screenB585100Boundary07424 screenB585100Rows07296_07424 :=
  screenB585100Block07296_07360.append screenB585100Block07360_07424

def screenB585100Rows07168_07424 : List CellEndpoint := screenB585100Rows07168_07296++screenB585100Rows07296_07424
theorem screenB585100Block07168_07424 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07168 screenB585100Boundary07424 screenB585100Rows07168_07424 :=
  screenB585100Block07168_07296.append screenB585100Block07296_07424

def screenB585100Rows07424_07488 : List CellEndpoint := screenB585100Rows07424_07456++screenB585100Rows07456_07488
theorem screenB585100Block07424_07488 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07424 screenB585100Boundary07488 screenB585100Rows07424_07488 :=
  screenB585100Block07424_07456.append screenB585100Block07456_07488

def screenB585100Rows07488_07552 : List CellEndpoint := screenB585100Rows07488_07520++screenB585100Rows07520_07552
theorem screenB585100Block07488_07552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07488 screenB585100Boundary07552 screenB585100Rows07488_07552 :=
  screenB585100Block07488_07520.append screenB585100Block07520_07552

def screenB585100Rows07424_07552 : List CellEndpoint := screenB585100Rows07424_07488++screenB585100Rows07488_07552
theorem screenB585100Block07424_07552 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07424 screenB585100Boundary07552 screenB585100Rows07424_07552 :=
  screenB585100Block07424_07488.append screenB585100Block07488_07552

def screenB585100Rows07552_07616 : List CellEndpoint := screenB585100Rows07552_07584++screenB585100Rows07584_07616
theorem screenB585100Block07552_07616 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07552 screenB585100Boundary07616 screenB585100Rows07552_07616 :=
  screenB585100Block07552_07584.append screenB585100Block07584_07616

def screenB585100Rows07616_07680 : List CellEndpoint := screenB585100Rows07616_07648++screenB585100Rows07648_07680
theorem screenB585100Block07616_07680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07616 screenB585100Boundary07680 screenB585100Rows07616_07680 :=
  screenB585100Block07616_07648.append screenB585100Block07648_07680

def screenB585100Rows07552_07680 : List CellEndpoint := screenB585100Rows07552_07616++screenB585100Rows07616_07680
theorem screenB585100Block07552_07680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07552 screenB585100Boundary07680 screenB585100Rows07552_07680 :=
  screenB585100Block07552_07616.append screenB585100Block07616_07680

def screenB585100Rows07424_07680 : List CellEndpoint := screenB585100Rows07424_07552++screenB585100Rows07552_07680
theorem screenB585100Block07424_07680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07424 screenB585100Boundary07680 screenB585100Rows07424_07680 :=
  screenB585100Block07424_07552.append screenB585100Block07552_07680

def screenB585100Rows07168_07680 : List CellEndpoint := screenB585100Rows07168_07424++screenB585100Rows07424_07680
theorem screenB585100Block07168_07680 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07168 screenB585100Boundary07680 screenB585100Rows07168_07680 :=
  screenB585100Block07168_07424.append screenB585100Block07424_07680

def screenB585100Rows07680_07744 : List CellEndpoint := screenB585100Rows07680_07712++screenB585100Rows07712_07744
theorem screenB585100Block07680_07744 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07680 screenB585100Boundary07744 screenB585100Rows07680_07744 :=
  screenB585100Block07680_07712.append screenB585100Block07712_07744

def screenB585100Rows07744_07808 : List CellEndpoint := screenB585100Rows07744_07776++screenB585100Rows07776_07808
theorem screenB585100Block07744_07808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07744 screenB585100Boundary07808 screenB585100Rows07744_07808 :=
  screenB585100Block07744_07776.append screenB585100Block07776_07808

def screenB585100Rows07680_07808 : List CellEndpoint := screenB585100Rows07680_07744++screenB585100Rows07744_07808
theorem screenB585100Block07680_07808 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07680 screenB585100Boundary07808 screenB585100Rows07680_07808 :=
  screenB585100Block07680_07744.append screenB585100Block07744_07808

def screenB585100Rows07808_07872 : List CellEndpoint := screenB585100Rows07808_07840++screenB585100Rows07840_07872
theorem screenB585100Block07808_07872 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07808 screenB585100Boundary07872 screenB585100Rows07808_07872 :=
  screenB585100Block07808_07840.append screenB585100Block07840_07872

def screenB585100Rows07872_07936 : List CellEndpoint := screenB585100Rows07872_07904++screenB585100Rows07904_07936
theorem screenB585100Block07872_07936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07872 screenB585100Boundary07936 screenB585100Rows07872_07936 :=
  screenB585100Block07872_07904.append screenB585100Block07904_07936

def screenB585100Rows07808_07936 : List CellEndpoint := screenB585100Rows07808_07872++screenB585100Rows07872_07936
theorem screenB585100Block07808_07936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07808 screenB585100Boundary07936 screenB585100Rows07808_07936 :=
  screenB585100Block07808_07872.append screenB585100Block07872_07936

def screenB585100Rows07680_07936 : List CellEndpoint := screenB585100Rows07680_07808++screenB585100Rows07808_07936
theorem screenB585100Block07680_07936 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07680 screenB585100Boundary07936 screenB585100Rows07680_07936 :=
  screenB585100Block07680_07808.append screenB585100Block07808_07936

def screenB585100Rows07936_08000 : List CellEndpoint := screenB585100Rows07936_07968++screenB585100Rows07968_08000
theorem screenB585100Block07936_08000 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07936 screenB585100Boundary08000 screenB585100Rows07936_08000 :=
  screenB585100Block07936_07968.append screenB585100Block07968_08000

def screenB585100Rows08000_08064 : List CellEndpoint := screenB585100Rows08000_08032++screenB585100Rows08032_08064
theorem screenB585100Block08000_08064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08000 screenB585100Boundary08064 screenB585100Rows08000_08064 :=
  screenB585100Block08000_08032.append screenB585100Block08032_08064

def screenB585100Rows07936_08064 : List CellEndpoint := screenB585100Rows07936_08000++screenB585100Rows08000_08064
theorem screenB585100Block07936_08064 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07936 screenB585100Boundary08064 screenB585100Rows07936_08064 :=
  screenB585100Block07936_08000.append screenB585100Block08000_08064

def screenB585100Rows08064_08128 : List CellEndpoint := screenB585100Rows08064_08096++screenB585100Rows08096_08128
theorem screenB585100Block08064_08128 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08064 screenB585100Boundary08128 screenB585100Rows08064_08128 :=
  screenB585100Block08064_08096.append screenB585100Block08096_08128

def screenB585100Rows08128_08192 : List CellEndpoint := screenB585100Rows08128_08160++screenB585100Rows08160_08192
theorem screenB585100Block08128_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08128 screenB585100Boundary08192 screenB585100Rows08128_08192 :=
  screenB585100Block08128_08160.append screenB585100Block08160_08192

def screenB585100Rows08064_08192 : List CellEndpoint := screenB585100Rows08064_08128++screenB585100Rows08128_08192
theorem screenB585100Block08064_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary08064 screenB585100Boundary08192 screenB585100Rows08064_08192 :=
  screenB585100Block08064_08128.append screenB585100Block08128_08192

def screenB585100Rows07936_08192 : List CellEndpoint := screenB585100Rows07936_08064++screenB585100Rows08064_08192
theorem screenB585100Block07936_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07936 screenB585100Boundary08192 screenB585100Rows07936_08192 :=
  screenB585100Block07936_08064.append screenB585100Block08064_08192

def screenB585100Rows07680_08192 : List CellEndpoint := screenB585100Rows07680_07936++screenB585100Rows07936_08192
theorem screenB585100Block07680_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07680 screenB585100Boundary08192 screenB585100Rows07680_08192 :=
  screenB585100Block07680_07936.append screenB585100Block07936_08192

def screenB585100Rows07168_08192 : List CellEndpoint := screenB585100Rows07168_07680++screenB585100Rows07680_08192
theorem screenB585100Block07168_08192 : GridCertificateBlock screenB585100Parameters screenB585100Boundary07168 screenB585100Boundary08192 screenB585100Rows07168_08192 :=
  screenB585100Block07168_07680.append screenB585100Block07680_08192

end V8.RealModel.ScreenGrid
