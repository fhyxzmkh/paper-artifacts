import V8Math.ScreenB577900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB577900Rows07168_07200 : List CellEndpoint := [
  ⟨3921378,4178659⟩,
  ⟨3921311,4178595⟩,
  ⟨3921243,4178532⟩,
  ⟨3921176,4178469⟩,
  ⟨3921109,4178405⟩,
  ⟨3921041,4178342⟩,
  ⟨3920974,4178278⟩,
  ⟨3920907,4178215⟩,
  ⟨3920839,4178151⟩,
  ⟨3920772,4178088⟩,
  ⟨3920705,4178025⟩,
  ⟨3920638,4177961⟩,
  ⟨3920570,4177898⟩,
  ⟨3920503,4177834⟩,
  ⟨3920436,4177771⟩,
  ⟨3920369,4177708⟩,
  ⟨3920301,4177644⟩,
  ⟨3920234,4177581⟩,
  ⟨3920167,4177518⟩,
  ⟨3920100,4177454⟩,
  ⟨3920033,4177391⟩,
  ⟨3919965,4177328⟩,
  ⟨3919898,4177265⟩,
  ⟨3919831,4177201⟩,
  ⟨3919764,4177138⟩,
  ⟨3919697,4177075⟩,
  ⟨3919630,4177011⟩,
  ⟨3919562,4176948⟩,
  ⟨3919495,4176885⟩,
  ⟨3919428,4176822⟩,
  ⟨3919361,4176758⟩,
  ⟨3919294,4176695⟩
]

theorem screenB577900Block07168_07200 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07168 screenB577900Boundary07200 screenB577900Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7168 screenB577900Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07200_07232 : List CellEndpoint := [
  ⟨3919227,4176632⟩,
  ⟨3919160,4176569⟩,
  ⟨3919093,4176506⟩,
  ⟨3919026,4176442⟩,
  ⟨3918958,4176379⟩,
  ⟨3918891,4176316⟩,
  ⟨3918824,4176253⟩,
  ⟨3918757,4176190⟩,
  ⟨3918690,4176127⟩,
  ⟨3918623,4176063⟩,
  ⟨3918556,4176000⟩,
  ⟨3918489,4175937⟩,
  ⟨3918422,4175874⟩,
  ⟨3918355,4175811⟩,
  ⟨3918288,4175748⟩,
  ⟨3918221,4175685⟩,
  ⟨3918154,4175622⟩,
  ⟨3918087,4175558⟩,
  ⟨3918020,4175495⟩,
  ⟨3917953,4175432⟩,
  ⟨3917886,4175369⟩,
  ⟨3917819,4175306⟩,
  ⟨3917753,4175243⟩,
  ⟨3917686,4175180⟩,
  ⟨3917619,4175117⟩,
  ⟨3917552,4175054⟩,
  ⟨3917485,4174991⟩,
  ⟨3917418,4174928⟩,
  ⟨3917351,4174865⟩,
  ⟨3917284,4174802⟩,
  ⟨3917217,4174739⟩,
  ⟨3917151,4174676⟩
]

theorem screenB577900Block07200_07232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07200 screenB577900Boundary07232 screenB577900Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7200 screenB577900Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07232_07264 : List CellEndpoint := [
  ⟨3917084,4174613⟩,
  ⟨3917017,4174550⟩,
  ⟨3916950,4174487⟩,
  ⟨3916883,4174424⟩,
  ⟨3916816,4174361⟩,
  ⟨3916750,4174298⟩,
  ⟨3916683,4174236⟩,
  ⟨3916616,4174173⟩,
  ⟨3916549,4174110⟩,
  ⟨3916482,4174047⟩,
  ⟨3916416,4173984⟩,
  ⟨3916349,4173921⟩,
  ⟨3916282,4173858⟩,
  ⟨3916215,4173795⟩,
  ⟨3916149,4173732⟩,
  ⟨3916082,4173670⟩,
  ⟨3916015,4173607⟩,
  ⟨3915949,4173544⟩,
  ⟨3915882,4173481⟩,
  ⟨3915815,4173418⟩,
  ⟨3915748,4173356⟩,
  ⟨3915682,4173293⟩,
  ⟨3915615,4173230⟩,
  ⟨3915548,4173167⟩,
  ⟨3915482,4173104⟩,
  ⟨3915415,4173042⟩,
  ⟨3915349,4172979⟩,
  ⟨3915282,4172916⟩,
  ⟨3915215,4172853⟩,
  ⟨3915149,4172791⟩,
  ⟨3915082,4172728⟩,
  ⟨3915015,4172665⟩
]

theorem screenB577900Block07232_07264 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07232 screenB577900Boundary07264 screenB577900Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7232 screenB577900Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07264_07296 : List CellEndpoint := [
  ⟨3914949,4172602⟩,
  ⟨3914882,4172540⟩,
  ⟨3914816,4172477⟩,
  ⟨3914749,4172414⟩,
  ⟨3914683,4172352⟩,
  ⟨3914616,4172289⟩,
  ⟨3914550,4172226⟩,
  ⟨3914483,4172164⟩,
  ⟨3914417,4172101⟩,
  ⟨3914350,4172038⟩,
  ⟨3914283,4171976⟩,
  ⟨3914217,4171913⟩,
  ⟨3914151,4171850⟩,
  ⟨3914084,4171788⟩,
  ⟨3914018,4171725⟩,
  ⟨3913951,4171663⟩,
  ⟨3913885,4171600⟩,
  ⟨3913818,4171537⟩,
  ⟨3913752,4171475⟩,
  ⟨3913685,4171412⟩,
  ⟨3913619,4171350⟩,
  ⟨3913552,4171287⟩,
  ⟨3913486,4171225⟩,
  ⟨3913420,4171162⟩,
  ⟨3913353,4171100⟩,
  ⟨3913287,4171037⟩,
  ⟨3913221,4170975⟩,
  ⟨3913154,4170912⟩,
  ⟨3913088,4170850⟩,
  ⟨3913021,4170787⟩,
  ⟨3912955,4170725⟩,
  ⟨3912889,4170662⟩
]

theorem screenB577900Block07264_07296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07264 screenB577900Boundary07296 screenB577900Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7264 screenB577900Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07296_07328 : List CellEndpoint := [
  ⟨3912822,4170600⟩,
  ⟨3912756,4170537⟩,
  ⟨3912690,4170475⟩,
  ⟨3912623,4170412⟩,
  ⟨3912557,4170350⟩,
  ⟨3912491,4170287⟩,
  ⟨3912425,4170225⟩,
  ⟨3912358,4170163⟩,
  ⟨3912292,4170100⟩,
  ⟨3912226,4170038⟩,
  ⟨3912160,4169975⟩,
  ⟨3912093,4169913⟩,
  ⟨3912027,4169851⟩,
  ⟨3911961,4169788⟩,
  ⟨3911895,4169726⟩,
  ⟨3911828,4169664⟩,
  ⟨3911762,4169601⟩,
  ⟨3911696,4169539⟩,
  ⟨3911630,4169476⟩,
  ⟨3911564,4169414⟩,
  ⟨3911497,4169352⟩,
  ⟨3911431,4169290⟩,
  ⟨3911365,4169227⟩,
  ⟨3911299,4169165⟩,
  ⟨3911233,4169103⟩,
  ⟨3911167,4169040⟩,
  ⟨3911101,4168978⟩,
  ⟨3911034,4168916⟩,
  ⟨3910968,4168854⟩,
  ⟨3910902,4168791⟩,
  ⟨3910836,4168729⟩,
  ⟨3910770,4168667⟩
]

theorem screenB577900Block07296_07328 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07296 screenB577900Boundary07328 screenB577900Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7296 screenB577900Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07328_07360 : List CellEndpoint := [
  ⟨3910704,4168605⟩,
  ⟨3910638,4168542⟩,
  ⟨3910572,4168480⟩,
  ⟨3910506,4168418⟩,
  ⟨3910440,4168356⟩,
  ⟨3910374,4168294⟩,
  ⟨3910308,4168232⟩,
  ⟨3910242,4168169⟩,
  ⟨3910176,4168107⟩,
  ⟨3910110,4168045⟩,
  ⟨3910044,4167983⟩,
  ⟨3909978,4167921⟩,
  ⟨3909912,4167859⟩,
  ⟨3909846,4167796⟩,
  ⟨3909780,4167734⟩,
  ⟨3909714,4167672⟩,
  ⟨3909648,4167610⟩,
  ⟨3909582,4167548⟩,
  ⟨3909516,4167486⟩,
  ⟨3909450,4167424⟩,
  ⟨3909384,4167362⟩,
  ⟨3909318,4167300⟩,
  ⟨3909252,4167238⟩,
  ⟨3909186,4167176⟩,
  ⟨3909120,4167114⟩,
  ⟨3909054,4167052⟩,
  ⟨3908989,4166990⟩,
  ⟨3908923,4166928⟩,
  ⟨3908857,4166866⟩,
  ⟨3908791,4166804⟩,
  ⟨3908725,4166742⟩,
  ⟨3908659,4166680⟩
]

theorem screenB577900Block07328_07360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07328 screenB577900Boundary07360 screenB577900Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7328 screenB577900Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07360_07392 : List CellEndpoint := [
  ⟨3908593,4166618⟩,
  ⟨3908528,4166556⟩,
  ⟨3908462,4166494⟩,
  ⟨3908396,4166432⟩,
  ⟨3908330,4166370⟩,
  ⟨3908264,4166308⟩,
  ⟨3908199,4166246⟩,
  ⟨3908133,4166184⟩,
  ⟨3908067,4166122⟩,
  ⟨3908001,4166060⟩,
  ⟨3907936,4165998⟩,
  ⟨3907870,4165936⟩,
  ⟨3907804,4165874⟩,
  ⟨3907738,4165813⟩,
  ⟨3907673,4165751⟩,
  ⟨3907607,4165689⟩,
  ⟨3907541,4165627⟩,
  ⟨3907476,4165565⟩,
  ⟨3907410,4165503⟩,
  ⟨3907344,4165441⟩,
  ⟨3907279,4165380⟩,
  ⟨3907213,4165318⟩,
  ⟨3907147,4165256⟩,
  ⟨3907082,4165194⟩,
  ⟨3907016,4165132⟩,
  ⟨3906950,4165071⟩,
  ⟨3906885,4165009⟩,
  ⟨3906819,4164947⟩,
  ⟨3906753,4164885⟩,
  ⟨3906688,4164824⟩,
  ⟨3906622,4164762⟩,
  ⟨3906557,4164700⟩
]

theorem screenB577900Block07360_07392 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07360 screenB577900Boundary07392 screenB577900Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7360 screenB577900Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07392_07424 : List CellEndpoint := [
  ⟨3906491,4164638⟩,
  ⟨3906425,4164577⟩,
  ⟨3906360,4164515⟩,
  ⟨3906294,4164453⟩,
  ⟨3906229,4164391⟩,
  ⟨3906163,4164330⟩,
  ⟨3906098,4164268⟩,
  ⟨3906032,4164206⟩,
  ⟨3905967,4164145⟩,
  ⟨3905901,4164083⟩,
  ⟨3905836,4164021⟩,
  ⟨3905770,4163960⟩,
  ⟨3905705,4163898⟩,
  ⟨3905639,4163836⟩,
  ⟨3905574,4163775⟩,
  ⟨3905508,4163713⟩,
  ⟨3905443,4163652⟩,
  ⟨3905377,4163590⟩,
  ⟨3905312,4163528⟩,
  ⟨3905246,4163467⟩,
  ⟨3905181,4163405⟩,
  ⟨3905116,4163344⟩,
  ⟨3905050,4163282⟩,
  ⟨3904985,4163220⟩,
  ⟨3904919,4163159⟩,
  ⟨3904854,4163097⟩,
  ⟨3904789,4163036⟩,
  ⟨3904723,4162974⟩,
  ⟨3904658,4162913⟩,
  ⟨3904593,4162851⟩,
  ⟨3904527,4162790⟩,
  ⟨3904462,4162728⟩
]

theorem screenB577900Block07392_07424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07392 screenB577900Boundary07424 screenB577900Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7392 screenB577900Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07424_07456 : List CellEndpoint := [
  ⟨3904396,4162667⟩,
  ⟨3904331,4162605⟩,
  ⟨3904266,4162544⟩,
  ⟨3904201,4162482⟩,
  ⟨3904135,4162421⟩,
  ⟨3904070,4162359⟩,
  ⟨3904005,4162298⟩,
  ⟨3903939,4162236⟩,
  ⟨3903874,4162175⟩,
  ⟨3903809,4162114⟩,
  ⟨3903744,4162052⟩,
  ⟨3903678,4161991⟩,
  ⟨3903613,4161929⟩,
  ⟨3903548,4161868⟩,
  ⟨3903483,4161807⟩,
  ⟨3903417,4161745⟩,
  ⟨3903352,4161684⟩,
  ⟨3903287,4161622⟩,
  ⟨3903222,4161561⟩,
  ⟨3903157,4161500⟩,
  ⟨3903091,4161438⟩,
  ⟨3903026,4161377⟩,
  ⟨3902961,4161316⟩,
  ⟨3902896,4161254⟩,
  ⟨3902831,4161193⟩,
  ⟨3902766,4161132⟩,
  ⟨3902700,4161070⟩,
  ⟨3902635,4161009⟩,
  ⟨3902570,4160948⟩,
  ⟨3902505,4160887⟩,
  ⟨3902440,4160825⟩,
  ⟨3902375,4160764⟩
]

theorem screenB577900Block07424_07456 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07424 screenB577900Boundary07456 screenB577900Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7424 screenB577900Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07456_07488 : List CellEndpoint := [
  ⟨3902310,4160703⟩,
  ⟨3902245,4160641⟩,
  ⟨3902180,4160580⟩,
  ⟨3902115,4160519⟩,
  ⟨3902050,4160458⟩,
  ⟨3901984,4160397⟩,
  ⟨3901919,4160335⟩,
  ⟨3901854,4160274⟩,
  ⟨3901789,4160213⟩,
  ⟨3901724,4160152⟩,
  ⟨3901659,4160091⟩,
  ⟨3901594,4160029⟩,
  ⟨3901529,4159968⟩,
  ⟨3901464,4159907⟩,
  ⟨3901399,4159846⟩,
  ⟨3901334,4159785⟩,
  ⟨3901269,4159724⟩,
  ⟨3901204,4159662⟩,
  ⟨3901139,4159601⟩,
  ⟨3901075,4159540⟩,
  ⟨3901010,4159479⟩,
  ⟨3900945,4159418⟩,
  ⟨3900880,4159357⟩,
  ⟨3900815,4159296⟩,
  ⟨3900750,4159235⟩,
  ⟨3900685,4159174⟩,
  ⟨3900620,4159113⟩,
  ⟨3900555,4159051⟩,
  ⟨3900490,4158990⟩,
  ⟨3900425,4158929⟩,
  ⟨3900361,4158868⟩,
  ⟨3900296,4158807⟩
]

theorem screenB577900Block07456_07488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07456 screenB577900Boundary07488 screenB577900Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7456 screenB577900Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07488_07520 : List CellEndpoint := [
  ⟨3900231,4158746⟩,
  ⟨3900166,4158685⟩,
  ⟨3900101,4158624⟩,
  ⟨3900036,4158563⟩,
  ⟨3899972,4158502⟩,
  ⟨3899907,4158441⟩,
  ⟨3899842,4158380⟩,
  ⟨3899777,4158319⟩,
  ⟨3899712,4158258⟩,
  ⟨3899648,4158197⟩,
  ⟨3899583,4158136⟩,
  ⟨3899518,4158076⟩,
  ⟨3899453,4158015⟩,
  ⟨3899388,4157954⟩,
  ⟨3899324,4157893⟩,
  ⟨3899259,4157832⟩,
  ⟨3899194,4157771⟩,
  ⟨3899130,4157710⟩,
  ⟨3899065,4157649⟩,
  ⟨3899000,4157588⟩,
  ⟨3898935,4157527⟩,
  ⟨3898871,4157466⟩,
  ⟨3898806,4157406⟩,
  ⟨3898741,4157345⟩,
  ⟨3898677,4157284⟩,
  ⟨3898612,4157223⟩,
  ⟨3898547,4157162⟩,
  ⟨3898483,4157101⟩,
  ⟨3898418,4157041⟩,
  ⟨3898353,4156980⟩,
  ⟨3898289,4156919⟩,
  ⟨3898224,4156858⟩
]

theorem screenB577900Block07488_07520 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07488 screenB577900Boundary07520 screenB577900Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7488 screenB577900Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07520_07552 : List CellEndpoint := [
  ⟨3898160,4156797⟩,
  ⟨3898095,4156737⟩,
  ⟨3898030,4156676⟩,
  ⟨3897966,4156615⟩,
  ⟨3897901,4156554⟩,
  ⟨3897837,4156494⟩,
  ⟨3897772,4156433⟩,
  ⟨3897708,4156372⟩,
  ⟨3897643,4156311⟩,
  ⟨3897578,4156251⟩,
  ⟨3897514,4156190⟩,
  ⟨3897449,4156129⟩,
  ⟨3897385,4156068⟩,
  ⟨3897320,4156008⟩,
  ⟨3897256,4155947⟩,
  ⟨3897191,4155886⟩,
  ⟨3897127,4155826⟩,
  ⟨3897062,4155765⟩,
  ⟨3896998,4155704⟩,
  ⟨3896933,4155644⟩,
  ⟨3896869,4155583⟩,
  ⟨3896804,4155522⟩,
  ⟨3896740,4155462⟩,
  ⟨3896676,4155401⟩,
  ⟨3896611,4155341⟩,
  ⟨3896547,4155280⟩,
  ⟨3896482,4155219⟩,
  ⟨3896418,4155159⟩,
  ⟨3896353,4155098⟩,
  ⟨3896289,4155038⟩,
  ⟨3896225,4154977⟩,
  ⟨3896160,4154917⟩
]

theorem screenB577900Block07520_07552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07520 screenB577900Boundary07552 screenB577900Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7520 screenB577900Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07552_07584 : List CellEndpoint := [
  ⟨3896096,4154856⟩,
  ⟨3896032,4154795⟩,
  ⟨3895967,4154735⟩,
  ⟨3895903,4154674⟩,
  ⟨3895839,4154614⟩,
  ⟨3895774,4154553⟩,
  ⟨3895710,4154493⟩,
  ⟨3895646,4154432⟩,
  ⟨3895581,4154372⟩,
  ⟨3895517,4154311⟩,
  ⟨3895453,4154251⟩,
  ⟨3895388,4154190⟩,
  ⟨3895324,4154130⟩,
  ⟨3895260,4154069⟩,
  ⟨3895196,4154009⟩,
  ⟨3895131,4153948⟩,
  ⟨3895067,4153888⟩,
  ⟨3895003,4153828⟩,
  ⟨3894939,4153767⟩,
  ⟨3894874,4153707⟩,
  ⟨3894810,4153646⟩,
  ⟨3894746,4153586⟩,
  ⟨3894682,4153526⟩,
  ⟨3894617,4153465⟩,
  ⟨3894553,4153405⟩,
  ⟨3894489,4153344⟩,
  ⟨3894425,4153284⟩,
  ⟨3894361,4153224⟩,
  ⟨3894297,4153163⟩,
  ⟨3894232,4153103⟩,
  ⟨3894168,4153043⟩,
  ⟨3894104,4152982⟩
]

theorem screenB577900Block07552_07584 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07552 screenB577900Boundary07584 screenB577900Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7552 screenB577900Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07584_07616 : List CellEndpoint := [
  ⟨3894040,4152922⟩,
  ⟨3893976,4152862⟩,
  ⟨3893912,4152801⟩,
  ⟨3893848,4152741⟩,
  ⟨3893783,4152681⟩,
  ⟨3893719,4152620⟩,
  ⟨3893655,4152560⟩,
  ⟨3893591,4152500⟩,
  ⟨3893527,4152440⟩,
  ⟨3893463,4152379⟩,
  ⟨3893399,4152319⟩,
  ⟨3893335,4152259⟩,
  ⟨3893271,4152199⟩,
  ⟨3893207,4152138⟩,
  ⟨3893143,4152078⟩,
  ⟨3893079,4152018⟩,
  ⟨3893015,4151958⟩,
  ⟨3892951,4151897⟩,
  ⟨3892887,4151837⟩,
  ⟨3892823,4151777⟩,
  ⟨3892759,4151717⟩,
  ⟨3892695,4151657⟩,
  ⟨3892631,4151597⟩,
  ⟨3892567,4151536⟩,
  ⟨3892503,4151476⟩,
  ⟨3892439,4151416⟩,
  ⟨3892375,4151356⟩,
  ⟨3892311,4151296⟩,
  ⟨3892247,4151236⟩,
  ⟨3892183,4151176⟩,
  ⟨3892119,4151115⟩,
  ⟨3892055,4151055⟩
]

theorem screenB577900Block07584_07616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07584 screenB577900Boundary07616 screenB577900Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7584 screenB577900Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07616_07648 : List CellEndpoint := [
  ⟨3891991,4150995⟩,
  ⟨3891928,4150935⟩,
  ⟨3891864,4150875⟩,
  ⟨3891800,4150815⟩,
  ⟨3891736,4150755⟩,
  ⟨3891672,4150695⟩,
  ⟨3891608,4150635⟩,
  ⟨3891544,4150575⟩,
  ⟨3891480,4150515⟩,
  ⟨3891417,4150455⟩,
  ⟨3891353,4150395⟩,
  ⟨3891289,4150335⟩,
  ⟨3891225,4150275⟩,
  ⟨3891161,4150215⟩,
  ⟨3891098,4150155⟩,
  ⟨3891034,4150095⟩,
  ⟨3890970,4150035⟩,
  ⟨3890906,4149975⟩,
  ⟨3890842,4149915⟩,
  ⟨3890779,4149855⟩,
  ⟨3890715,4149795⟩,
  ⟨3890651,4149735⟩,
  ⟨3890587,4149675⟩,
  ⟨3890524,4149615⟩,
  ⟨3890460,4149555⟩,
  ⟨3890396,4149495⟩,
  ⟨3890332,4149435⟩,
  ⟨3890269,4149375⟩,
  ⟨3890205,4149315⟩,
  ⟨3890141,4149255⟩,
  ⟨3890078,4149195⟩,
  ⟨3890014,4149136⟩
]

theorem screenB577900Block07616_07648 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07616 screenB577900Boundary07648 screenB577900Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7616 screenB577900Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07648_07680 : List CellEndpoint := [
  ⟨3889950,4149076⟩,
  ⟨3889887,4149016⟩,
  ⟨3889823,4148956⟩,
  ⟨3889759,4148896⟩,
  ⟨3889696,4148836⟩,
  ⟨3889632,4148776⟩,
  ⟨3889568,4148717⟩,
  ⟨3889505,4148657⟩,
  ⟨3889441,4148597⟩,
  ⟨3889378,4148537⟩,
  ⟨3889314,4148477⟩,
  ⟨3889250,4148418⟩,
  ⟨3889187,4148358⟩,
  ⟨3889123,4148298⟩,
  ⟨3889060,4148238⟩,
  ⟨3888996,4148178⟩,
  ⟨3888932,4148119⟩,
  ⟨3888869,4148059⟩,
  ⟨3888805,4147999⟩,
  ⟨3888742,4147939⟩,
  ⟨3888678,4147880⟩,
  ⟨3888615,4147820⟩,
  ⟨3888551,4147760⟩,
  ⟨3888488,4147701⟩,
  ⟨3888424,4147641⟩,
  ⟨3888361,4147581⟩,
  ⟨3888297,4147522⟩,
  ⟨3888234,4147462⟩,
  ⟨3888170,4147402⟩,
  ⟨3888107,4147342⟩,
  ⟨3888043,4147283⟩,
  ⟨3887980,4147223⟩
]

theorem screenB577900Block07648_07680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07648 screenB577900Boundary07680 screenB577900Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7648 screenB577900Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07680_07712 : List CellEndpoint := [
  ⟨3887917,4147164⟩,
  ⟨3887853,4147104⟩,
  ⟨3887790,4147044⟩,
  ⟨3887726,4146985⟩,
  ⟨3887663,4146925⟩,
  ⟨3887599,4146865⟩,
  ⟨3887536,4146806⟩,
  ⟨3887473,4146746⟩,
  ⟨3887409,4146687⟩,
  ⟨3887346,4146627⟩,
  ⟨3887283,4146567⟩,
  ⟨3887219,4146508⟩,
  ⟨3887156,4146448⟩,
  ⟨3887092,4146389⟩,
  ⟨3887029,4146329⟩,
  ⟨3886966,4146270⟩,
  ⟨3886902,4146210⟩,
  ⟨3886839,4146151⟩,
  ⟨3886776,4146091⟩,
  ⟨3886712,4146032⟩,
  ⟨3886649,4145972⟩,
  ⟨3886586,4145912⟩,
  ⟨3886523,4145853⟩,
  ⟨3886459,4145794⟩,
  ⟨3886396,4145734⟩,
  ⟨3886333,4145675⟩,
  ⟨3886270,4145615⟩,
  ⟨3886206,4145556⟩,
  ⟨3886143,4145496⟩,
  ⟨3886080,4145437⟩,
  ⟨3886017,4145377⟩,
  ⟨3885953,4145318⟩
]

theorem screenB577900Block07680_07712 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07680 screenB577900Boundary07712 screenB577900Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7680 screenB577900Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07712_07744 : List CellEndpoint := [
  ⟨3885890,4145258⟩,
  ⟨3885827,4145199⟩,
  ⟨3885764,4145140⟩,
  ⟨3885701,4145080⟩,
  ⟨3885637,4145021⟩,
  ⟨3885574,4144961⟩,
  ⟨3885511,4144902⟩,
  ⟨3885448,4144843⟩,
  ⟨3885385,4144783⟩,
  ⟨3885322,4144724⟩,
  ⟨3885258,4144665⟩,
  ⟨3885195,4144605⟩,
  ⟨3885132,4144546⟩,
  ⟨3885069,4144487⟩,
  ⟨3885006,4144427⟩,
  ⟨3884943,4144368⟩,
  ⟨3884880,4144309⟩,
  ⟨3884817,4144249⟩,
  ⟨3884754,4144190⟩,
  ⟨3884690,4144131⟩,
  ⟨3884627,4144071⟩,
  ⟨3884564,4144012⟩,
  ⟨3884501,4143953⟩,
  ⟨3884438,4143894⟩,
  ⟨3884375,4143834⟩,
  ⟨3884312,4143775⟩,
  ⟨3884249,4143716⟩,
  ⟨3884186,4143657⟩,
  ⟨3884123,4143597⟩,
  ⟨3884060,4143538⟩,
  ⟨3883997,4143479⟩,
  ⟨3883934,4143420⟩
]

theorem screenB577900Block07712_07744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07712 screenB577900Boundary07744 screenB577900Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7712 screenB577900Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07744_07776 : List CellEndpoint := [
  ⟨3883871,4143360⟩,
  ⟨3883808,4143301⟩,
  ⟨3883745,4143242⟩,
  ⟨3883682,4143183⟩,
  ⟨3883619,4143124⟩,
  ⟨3883556,4143065⟩,
  ⟨3883493,4143005⟩,
  ⟨3883430,4142946⟩,
  ⟨3883367,4142887⟩,
  ⟨3883304,4142828⟩,
  ⟨3883242,4142769⟩,
  ⟨3883179,4142710⟩,
  ⟨3883116,4142651⟩,
  ⟨3883053,4142591⟩,
  ⟨3882990,4142532⟩,
  ⟨3882927,4142473⟩,
  ⟨3882864,4142414⟩,
  ⟨3882801,4142355⟩,
  ⟨3882738,4142296⟩,
  ⟨3882676,4142237⟩,
  ⟨3882613,4142178⟩,
  ⟨3882550,4142119⟩,
  ⟨3882487,4142060⟩,
  ⟨3882424,4142001⟩,
  ⟨3882361,4141942⟩,
  ⟨3882299,4141883⟩,
  ⟨3882236,4141824⟩,
  ⟨3882173,4141765⟩,
  ⟨3882110,4141705⟩,
  ⟨3882047,4141646⟩,
  ⟨3881985,4141587⟩,
  ⟨3881922,4141528⟩
]

theorem screenB577900Block07744_07776 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07744 screenB577900Boundary07776 screenB577900Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7744 screenB577900Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07776_07808 : List CellEndpoint := [
  ⟨3881859,4141470⟩,
  ⟨3881796,4141411⟩,
  ⟨3881734,4141352⟩,
  ⟨3881671,4141293⟩,
  ⟨3881608,4141234⟩,
  ⟨3881545,4141175⟩,
  ⟨3881483,4141116⟩,
  ⟨3881420,4141057⟩,
  ⟨3881357,4140998⟩,
  ⟨3881294,4140939⟩,
  ⟨3881232,4140880⟩,
  ⟨3881169,4140821⟩,
  ⟨3881106,4140762⟩,
  ⟨3881044,4140703⟩,
  ⟨3880981,4140644⟩,
  ⟨3880918,4140586⟩,
  ⟨3880856,4140527⟩,
  ⟨3880793,4140468⟩,
  ⟨3880730,4140409⟩,
  ⟨3880668,4140350⟩,
  ⟨3880605,4140291⟩,
  ⟨3880543,4140232⟩,
  ⟨3880480,4140174⟩,
  ⟨3880417,4140115⟩,
  ⟨3880355,4140056⟩,
  ⟨3880292,4139997⟩,
  ⟨3880230,4139938⟩,
  ⟨3880167,4139879⟩,
  ⟨3880104,4139821⟩,
  ⟨3880042,4139762⟩,
  ⟨3879979,4139703⟩,
  ⟨3879917,4139644⟩
]

theorem screenB577900Block07776_07808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07776 screenB577900Boundary07808 screenB577900Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7776 screenB577900Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07808_07840 : List CellEndpoint := [
  ⟨3879854,4139586⟩,
  ⟨3879792,4139527⟩,
  ⟨3879729,4139468⟩,
  ⟨3879667,4139409⟩,
  ⟨3879604,4139351⟩,
  ⟨3879542,4139292⟩,
  ⟨3879479,4139233⟩,
  ⟨3879417,4139174⟩,
  ⟨3879354,4139116⟩,
  ⟨3879292,4139057⟩,
  ⟨3879229,4138998⟩,
  ⟨3879167,4138940⟩,
  ⟨3879104,4138881⟩,
  ⟨3879042,4138822⟩,
  ⟨3878979,4138764⟩,
  ⟨3878917,4138705⟩,
  ⟨3878854,4138646⟩,
  ⟨3878792,4138588⟩,
  ⟨3878730,4138529⟩,
  ⟨3878667,4138470⟩,
  ⟨3878605,4138412⟩,
  ⟨3878542,4138353⟩,
  ⟨3878480,4138294⟩,
  ⟨3878418,4138236⟩,
  ⟨3878355,4138177⟩,
  ⟨3878293,4138119⟩,
  ⟨3878231,4138060⟩,
  ⟨3878168,4138001⟩,
  ⟨3878106,4137943⟩,
  ⟨3878043,4137884⟩,
  ⟨3877981,4137826⟩,
  ⟨3877919,4137767⟩
]

theorem screenB577900Block07808_07840 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07808 screenB577900Boundary07840 screenB577900Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7808 screenB577900Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07840_07872 : List CellEndpoint := [
  ⟨3877856,4137709⟩,
  ⟨3877794,4137650⟩,
  ⟨3877732,4137591⟩,
  ⟨3877670,4137533⟩,
  ⟨3877607,4137474⟩,
  ⟨3877545,4137416⟩,
  ⟨3877483,4137357⟩,
  ⟨3877420,4137299⟩,
  ⟨3877358,4137240⟩,
  ⟨3877296,4137182⟩,
  ⟨3877234,4137123⟩,
  ⟨3877171,4137065⟩,
  ⟨3877109,4137006⟩,
  ⟨3877047,4136948⟩,
  ⟨3876985,4136889⟩,
  ⟨3876922,4136831⟩,
  ⟨3876860,4136773⟩,
  ⟨3876798,4136714⟩,
  ⟨3876736,4136656⟩,
  ⟨3876674,4136597⟩,
  ⟨3876611,4136539⟩,
  ⟨3876549,4136480⟩,
  ⟨3876487,4136422⟩,
  ⟨3876425,4136364⟩,
  ⟨3876363,4136305⟩,
  ⟨3876301,4136247⟩,
  ⟨3876238,4136189⟩,
  ⟨3876176,4136130⟩,
  ⟨3876114,4136072⟩,
  ⟨3876052,4136013⟩,
  ⟨3875990,4135955⟩,
  ⟨3875928,4135897⟩
]

theorem screenB577900Block07840_07872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07840 screenB577900Boundary07872 screenB577900Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7840 screenB577900Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07872_07904 : List CellEndpoint := [
  ⟨3875866,4135838⟩,
  ⟨3875804,4135780⟩,
  ⟨3875741,4135722⟩,
  ⟨3875679,4135663⟩,
  ⟨3875617,4135605⟩,
  ⟨3875555,4135547⟩,
  ⟨3875493,4135488⟩,
  ⟨3875431,4135430⟩,
  ⟨3875369,4135372⟩,
  ⟨3875307,4135314⟩,
  ⟨3875245,4135255⟩,
  ⟨3875183,4135197⟩,
  ⟨3875121,4135139⟩,
  ⟨3875059,4135081⟩,
  ⟨3874997,4135022⟩,
  ⟨3874935,4134964⟩,
  ⟨3874873,4134906⟩,
  ⟨3874811,4134848⟩,
  ⟨3874749,4134789⟩,
  ⟨3874687,4134731⟩,
  ⟨3874625,4134673⟩,
  ⟨3874563,4134615⟩,
  ⟨3874501,4134557⟩,
  ⟨3874439,4134498⟩,
  ⟨3874377,4134440⟩,
  ⟨3874315,4134382⟩,
  ⟨3874253,4134324⟩,
  ⟨3874191,4134266⟩,
  ⟨3874130,4134208⟩,
  ⟨3874068,4134149⟩,
  ⟨3874006,4134091⟩,
  ⟨3873944,4134033⟩
]

theorem screenB577900Block07872_07904 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07872 screenB577900Boundary07904 screenB577900Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7872 screenB577900Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07904_07936 : List CellEndpoint := [
  ⟨3873882,4133975⟩,
  ⟨3873820,4133917⟩,
  ⟨3873758,4133859⟩,
  ⟨3873696,4133801⟩,
  ⟨3873634,4133743⟩,
  ⟨3873573,4133685⟩,
  ⟨3873511,4133626⟩,
  ⟨3873449,4133568⟩,
  ⟨3873387,4133510⟩,
  ⟨3873325,4133452⟩,
  ⟨3873263,4133394⟩,
  ⟨3873202,4133336⟩,
  ⟨3873140,4133278⟩,
  ⟨3873078,4133220⟩,
  ⟨3873016,4133162⟩,
  ⟨3872954,4133104⟩,
  ⟨3872893,4133046⟩,
  ⟨3872831,4132988⟩,
  ⟨3872769,4132930⟩,
  ⟨3872707,4132872⟩,
  ⟨3872646,4132814⟩,
  ⟨3872584,4132756⟩,
  ⟨3872522,4132698⟩,
  ⟨3872460,4132640⟩,
  ⟨3872399,4132582⟩,
  ⟨3872337,4132524⟩,
  ⟨3872275,4132466⟩,
  ⟨3872213,4132408⟩,
  ⟨3872152,4132350⟩,
  ⟨3872090,4132292⟩,
  ⟨3872028,4132234⟩,
  ⟨3871967,4132176⟩
]

theorem screenB577900Block07904_07936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07904 screenB577900Boundary07936 screenB577900Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7904 screenB577900Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07936_07968 : List CellEndpoint := [
  ⟨3871905,4132119⟩,
  ⟨3871843,4132061⟩,
  ⟨3871782,4132003⟩,
  ⟨3871720,4131945⟩,
  ⟨3871658,4131887⟩,
  ⟨3871597,4131829⟩,
  ⟨3871535,4131771⟩,
  ⟨3871474,4131713⟩,
  ⟨3871412,4131655⟩,
  ⟨3871350,4131598⟩,
  ⟨3871289,4131540⟩,
  ⟨3871227,4131482⟩,
  ⟨3871165,4131424⟩,
  ⟨3871104,4131366⟩,
  ⟨3871042,4131308⟩,
  ⟨3870981,4131251⟩,
  ⟨3870919,4131193⟩,
  ⟨3870858,4131135⟩,
  ⟨3870796,4131077⟩,
  ⟨3870734,4131019⟩,
  ⟨3870673,4130962⟩,
  ⟨3870611,4130904⟩,
  ⟨3870550,4130846⟩,
  ⟨3870488,4130788⟩,
  ⟨3870427,4130731⟩,
  ⟨3870365,4130673⟩,
  ⟨3870304,4130615⟩,
  ⟨3870242,4130557⟩,
  ⟨3870181,4130500⟩,
  ⟨3870119,4130442⟩,
  ⟨3870058,4130384⟩,
  ⟨3869996,4130326⟩
]

theorem screenB577900Block07936_07968 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07936 screenB577900Boundary07968 screenB577900Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7936 screenB577900Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07968_08000 : List CellEndpoint := [
  ⟨3869935,4130269⟩,
  ⟨3869874,4130211⟩,
  ⟨3869812,4130153⟩,
  ⟨3869751,4130096⟩,
  ⟨3869689,4130038⟩,
  ⟨3869628,4129980⟩,
  ⟨3869566,4129923⟩,
  ⟨3869505,4129865⟩,
  ⟨3869444,4129807⟩,
  ⟨3869382,4129750⟩,
  ⟨3869321,4129692⟩,
  ⟨3869259,4129634⟩,
  ⟨3869198,4129577⟩,
  ⟨3869137,4129519⟩,
  ⟨3869075,4129461⟩,
  ⟨3869014,4129404⟩,
  ⟨3868952,4129346⟩,
  ⟨3868891,4129289⟩,
  ⟨3868830,4129231⟩,
  ⟨3868768,4129173⟩,
  ⟨3868707,4129116⟩,
  ⟨3868646,4129058⟩,
  ⟨3868585,4129001⟩,
  ⟨3868523,4128943⟩,
  ⟨3868462,4128886⟩,
  ⟨3868401,4128828⟩,
  ⟨3868339,4128771⟩,
  ⟨3868278,4128713⟩,
  ⟨3868217,4128656⟩,
  ⟨3868155,4128598⟩,
  ⟨3868094,4128541⟩,
  ⟨3868033,4128483⟩
]

theorem screenB577900Block07968_08000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07968 screenB577900Boundary08000 screenB577900Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 7968 screenB577900Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08000_08032 : List CellEndpoint := [
  ⟨3867972,4128426⟩,
  ⟨3867910,4128368⟩,
  ⟨3867849,4128311⟩,
  ⟨3867788,4128253⟩,
  ⟨3867727,4128196⟩,
  ⟨3867666,4128138⟩,
  ⟨3867604,4128081⟩,
  ⟨3867543,4128023⟩,
  ⟨3867482,4127966⟩,
  ⟨3867421,4127908⟩,
  ⟨3867360,4127851⟩,
  ⟨3867298,4127793⟩,
  ⟨3867237,4127736⟩,
  ⟨3867176,4127679⟩,
  ⟨3867115,4127621⟩,
  ⟨3867054,4127564⟩,
  ⟨3866993,4127506⟩,
  ⟨3866931,4127449⟩,
  ⟨3866870,4127392⟩,
  ⟨3866809,4127334⟩,
  ⟨3866748,4127277⟩,
  ⟨3866687,4127220⟩,
  ⟨3866626,4127162⟩,
  ⟨3866565,4127105⟩,
  ⟨3866504,4127047⟩,
  ⟨3866443,4126990⟩,
  ⟨3866382,4126933⟩,
  ⟨3866321,4126875⟩,
  ⟨3866259,4126818⟩,
  ⟨3866198,4126761⟩,
  ⟨3866137,4126704⟩,
  ⟨3866076,4126646⟩
]

theorem screenB577900Block08000_08032 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08000 screenB577900Boundary08032 screenB577900Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8000 screenB577900Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08032_08064 : List CellEndpoint := [
  ⟨3866015,4126589⟩,
  ⟨3865954,4126532⟩,
  ⟨3865893,4126474⟩,
  ⟨3865832,4126417⟩,
  ⟨3865771,4126360⟩,
  ⟨3865710,4126303⟩,
  ⟨3865649,4126245⟩,
  ⟨3865588,4126188⟩,
  ⟨3865527,4126131⟩,
  ⟨3865466,4126074⟩,
  ⟨3865405,4126016⟩,
  ⟨3865344,4125959⟩,
  ⟨3865283,4125902⟩,
  ⟨3865222,4125845⟩,
  ⟨3865161,4125788⟩,
  ⟨3865100,4125730⟩,
  ⟨3865040,4125673⟩,
  ⟨3864979,4125616⟩,
  ⟨3864918,4125559⟩,
  ⟨3864857,4125502⟩,
  ⟨3864796,4125444⟩,
  ⟨3864735,4125387⟩,
  ⟨3864674,4125330⟩,
  ⟨3864613,4125273⟩,
  ⟨3864552,4125216⟩,
  ⟨3864491,4125159⟩,
  ⟨3864431,4125102⟩,
  ⟨3864370,4125044⟩,
  ⟨3864309,4124987⟩,
  ⟨3864248,4124930⟩,
  ⟨3864187,4124873⟩,
  ⟨3864126,4124816⟩
]

theorem screenB577900Block08032_08064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08032 screenB577900Boundary08064 screenB577900Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8032 screenB577900Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08064_08096 : List CellEndpoint := [
  ⟨3864065,4124759⟩,
  ⟨3864005,4124702⟩,
  ⟨3863944,4124645⟩,
  ⟨3863883,4124588⟩,
  ⟨3863822,4124531⟩,
  ⟨3863761,4124474⟩,
  ⟨3863701,4124417⟩,
  ⟨3863640,4124360⟩,
  ⟨3863579,4124302⟩,
  ⟨3863518,4124245⟩,
  ⟨3863457,4124188⟩,
  ⟨3863397,4124131⟩,
  ⟨3863336,4124074⟩,
  ⟨3863275,4124017⟩,
  ⟨3863214,4123960⟩,
  ⟨3863154,4123903⟩,
  ⟨3863093,4123846⟩,
  ⟨3863032,4123789⟩,
  ⟨3862971,4123732⟩,
  ⟨3862911,4123676⟩,
  ⟨3862850,4123619⟩,
  ⟨3862789,4123562⟩,
  ⟨3862729,4123505⟩,
  ⟨3862668,4123448⟩,
  ⟨3862607,4123391⟩,
  ⟨3862547,4123334⟩,
  ⟨3862486,4123277⟩,
  ⟨3862425,4123220⟩,
  ⟨3862365,4123163⟩,
  ⟨3862304,4123106⟩,
  ⟨3862243,4123049⟩,
  ⟨3862183,4122992⟩
]

theorem screenB577900Block08064_08096 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08064 screenB577900Boundary08096 screenB577900Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8064 screenB577900Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08096_08128 : List CellEndpoint := [
  ⟨3862122,4122936⟩,
  ⟨3862061,4122879⟩,
  ⟨3862001,4122822⟩,
  ⟨3861940,4122765⟩,
  ⟨3861880,4122708⟩,
  ⟨3861819,4122651⟩,
  ⟨3861758,4122594⟩,
  ⟨3861698,4122537⟩,
  ⟨3861637,4122481⟩,
  ⟨3861577,4122424⟩,
  ⟨3861516,4122367⟩,
  ⟨3861456,4122310⟩,
  ⟨3861395,4122253⟩,
  ⟨3861335,4122197⟩,
  ⟨3861274,4122140⟩,
  ⟨3861214,4122083⟩,
  ⟨3861153,4122026⟩,
  ⟨3861092,4121969⟩,
  ⟨3861032,4121913⟩,
  ⟨3860971,4121856⟩,
  ⟨3860911,4121799⟩,
  ⟨3860850,4121742⟩,
  ⟨3860790,4121686⟩,
  ⟨3860730,4121629⟩,
  ⟨3860669,4121572⟩,
  ⟨3860609,4121515⟩,
  ⟨3860548,4121459⟩,
  ⟨3860488,4121402⟩,
  ⟨3860427,4121345⟩,
  ⟨3860367,4121289⟩,
  ⟨3860306,4121232⟩,
  ⟨3860246,4121175⟩
]

theorem screenB577900Block08096_08128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08096 screenB577900Boundary08128 screenB577900Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8096 screenB577900Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08128_08160 : List CellEndpoint := [
  ⟨3860186,4121118⟩,
  ⟨3860125,4121062⟩,
  ⟨3860065,4121005⟩,
  ⟨3860004,4120948⟩,
  ⟨3859944,4120892⟩,
  ⟨3859884,4120835⟩,
  ⟨3859823,4120779⟩,
  ⟨3859763,4120722⟩,
  ⟨3859702,4120665⟩,
  ⟨3859642,4120609⟩,
  ⟨3859582,4120552⟩,
  ⟨3859521,4120495⟩,
  ⟨3859461,4120439⟩,
  ⟨3859401,4120382⟩,
  ⟨3859340,4120326⟩,
  ⟨3859280,4120269⟩,
  ⟨3859220,4120212⟩,
  ⟨3859159,4120156⟩,
  ⟨3859099,4120099⟩,
  ⟨3859039,4120043⟩,
  ⟨3858978,4119986⟩,
  ⟨3858918,4119930⟩,
  ⟨3858858,4119873⟩,
  ⟨3858798,4119816⟩,
  ⟨3858737,4119760⟩,
  ⟨3858677,4119703⟩,
  ⟨3858617,4119647⟩,
  ⟨3858557,4119590⟩,
  ⟨3858496,4119534⟩,
  ⟨3858436,4119477⟩,
  ⟨3858376,4119421⟩,
  ⟨3858316,4119364⟩
]

theorem screenB577900Block08128_08160 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08128 screenB577900Boundary08160 screenB577900Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8128 screenB577900Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows08160_08192 : List CellEndpoint := [
  ⟨3858255,4119308⟩,
  ⟨3858195,4119251⟩,
  ⟨3858135,4119195⟩,
  ⟨3858075,4119138⟩,
  ⟨3858015,4119082⟩,
  ⟨3857954,4119026⟩,
  ⟨3857894,4118969⟩,
  ⟨3857834,4118913⟩,
  ⟨3857774,4118856⟩,
  ⟨3857714,4118800⟩,
  ⟨3857654,4118743⟩,
  ⟨3857593,4118687⟩,
  ⟨3857533,4118631⟩,
  ⟨3857473,4118574⟩,
  ⟨3857413,4118518⟩,
  ⟨3857353,4118461⟩,
  ⟨3857293,4118405⟩,
  ⟨3857233,4118349⟩,
  ⟨3857173,4118292⟩,
  ⟨3857112,4118236⟩,
  ⟨3857052,4118180⟩,
  ⟨3856992,4118123⟩,
  ⟨3856932,4118067⟩,
  ⟨3856872,4118010⟩,
  ⟨3856812,4117954⟩,
  ⟨3856752,4117898⟩,
  ⟨3856692,4117841⟩,
  ⟨3856632,4117785⟩,
  ⟨3856572,4117729⟩,
  ⟨3856512,4117673⟩,
  ⟨3856452,4117616⟩,
  ⟨3856392,4117560⟩
]

theorem screenB577900Block08160_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08160 screenB577900Boundary08192 screenB577900Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 473000 200 184 2200000 8160 screenB577900Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB577900Rows07168_07232 : List CellEndpoint := screenB577900Rows07168_07200++screenB577900Rows07200_07232
theorem screenB577900Block07168_07232 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07168 screenB577900Boundary07232 screenB577900Rows07168_07232 :=
  screenB577900Block07168_07200.append screenB577900Block07200_07232

def screenB577900Rows07232_07296 : List CellEndpoint := screenB577900Rows07232_07264++screenB577900Rows07264_07296
theorem screenB577900Block07232_07296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07232 screenB577900Boundary07296 screenB577900Rows07232_07296 :=
  screenB577900Block07232_07264.append screenB577900Block07264_07296

def screenB577900Rows07168_07296 : List CellEndpoint := screenB577900Rows07168_07232++screenB577900Rows07232_07296
theorem screenB577900Block07168_07296 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07168 screenB577900Boundary07296 screenB577900Rows07168_07296 :=
  screenB577900Block07168_07232.append screenB577900Block07232_07296

def screenB577900Rows07296_07360 : List CellEndpoint := screenB577900Rows07296_07328++screenB577900Rows07328_07360
theorem screenB577900Block07296_07360 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07296 screenB577900Boundary07360 screenB577900Rows07296_07360 :=
  screenB577900Block07296_07328.append screenB577900Block07328_07360

def screenB577900Rows07360_07424 : List CellEndpoint := screenB577900Rows07360_07392++screenB577900Rows07392_07424
theorem screenB577900Block07360_07424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07360 screenB577900Boundary07424 screenB577900Rows07360_07424 :=
  screenB577900Block07360_07392.append screenB577900Block07392_07424

def screenB577900Rows07296_07424 : List CellEndpoint := screenB577900Rows07296_07360++screenB577900Rows07360_07424
theorem screenB577900Block07296_07424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07296 screenB577900Boundary07424 screenB577900Rows07296_07424 :=
  screenB577900Block07296_07360.append screenB577900Block07360_07424

def screenB577900Rows07168_07424 : List CellEndpoint := screenB577900Rows07168_07296++screenB577900Rows07296_07424
theorem screenB577900Block07168_07424 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07168 screenB577900Boundary07424 screenB577900Rows07168_07424 :=
  screenB577900Block07168_07296.append screenB577900Block07296_07424

def screenB577900Rows07424_07488 : List CellEndpoint := screenB577900Rows07424_07456++screenB577900Rows07456_07488
theorem screenB577900Block07424_07488 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07424 screenB577900Boundary07488 screenB577900Rows07424_07488 :=
  screenB577900Block07424_07456.append screenB577900Block07456_07488

def screenB577900Rows07488_07552 : List CellEndpoint := screenB577900Rows07488_07520++screenB577900Rows07520_07552
theorem screenB577900Block07488_07552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07488 screenB577900Boundary07552 screenB577900Rows07488_07552 :=
  screenB577900Block07488_07520.append screenB577900Block07520_07552

def screenB577900Rows07424_07552 : List CellEndpoint := screenB577900Rows07424_07488++screenB577900Rows07488_07552
theorem screenB577900Block07424_07552 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07424 screenB577900Boundary07552 screenB577900Rows07424_07552 :=
  screenB577900Block07424_07488.append screenB577900Block07488_07552

def screenB577900Rows07552_07616 : List CellEndpoint := screenB577900Rows07552_07584++screenB577900Rows07584_07616
theorem screenB577900Block07552_07616 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07552 screenB577900Boundary07616 screenB577900Rows07552_07616 :=
  screenB577900Block07552_07584.append screenB577900Block07584_07616

def screenB577900Rows07616_07680 : List CellEndpoint := screenB577900Rows07616_07648++screenB577900Rows07648_07680
theorem screenB577900Block07616_07680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07616 screenB577900Boundary07680 screenB577900Rows07616_07680 :=
  screenB577900Block07616_07648.append screenB577900Block07648_07680

def screenB577900Rows07552_07680 : List CellEndpoint := screenB577900Rows07552_07616++screenB577900Rows07616_07680
theorem screenB577900Block07552_07680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07552 screenB577900Boundary07680 screenB577900Rows07552_07680 :=
  screenB577900Block07552_07616.append screenB577900Block07616_07680

def screenB577900Rows07424_07680 : List CellEndpoint := screenB577900Rows07424_07552++screenB577900Rows07552_07680
theorem screenB577900Block07424_07680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07424 screenB577900Boundary07680 screenB577900Rows07424_07680 :=
  screenB577900Block07424_07552.append screenB577900Block07552_07680

def screenB577900Rows07168_07680 : List CellEndpoint := screenB577900Rows07168_07424++screenB577900Rows07424_07680
theorem screenB577900Block07168_07680 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07168 screenB577900Boundary07680 screenB577900Rows07168_07680 :=
  screenB577900Block07168_07424.append screenB577900Block07424_07680

def screenB577900Rows07680_07744 : List CellEndpoint := screenB577900Rows07680_07712++screenB577900Rows07712_07744
theorem screenB577900Block07680_07744 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07680 screenB577900Boundary07744 screenB577900Rows07680_07744 :=
  screenB577900Block07680_07712.append screenB577900Block07712_07744

def screenB577900Rows07744_07808 : List CellEndpoint := screenB577900Rows07744_07776++screenB577900Rows07776_07808
theorem screenB577900Block07744_07808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07744 screenB577900Boundary07808 screenB577900Rows07744_07808 :=
  screenB577900Block07744_07776.append screenB577900Block07776_07808

def screenB577900Rows07680_07808 : List CellEndpoint := screenB577900Rows07680_07744++screenB577900Rows07744_07808
theorem screenB577900Block07680_07808 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07680 screenB577900Boundary07808 screenB577900Rows07680_07808 :=
  screenB577900Block07680_07744.append screenB577900Block07744_07808

def screenB577900Rows07808_07872 : List CellEndpoint := screenB577900Rows07808_07840++screenB577900Rows07840_07872
theorem screenB577900Block07808_07872 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07808 screenB577900Boundary07872 screenB577900Rows07808_07872 :=
  screenB577900Block07808_07840.append screenB577900Block07840_07872

def screenB577900Rows07872_07936 : List CellEndpoint := screenB577900Rows07872_07904++screenB577900Rows07904_07936
theorem screenB577900Block07872_07936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07872 screenB577900Boundary07936 screenB577900Rows07872_07936 :=
  screenB577900Block07872_07904.append screenB577900Block07904_07936

def screenB577900Rows07808_07936 : List CellEndpoint := screenB577900Rows07808_07872++screenB577900Rows07872_07936
theorem screenB577900Block07808_07936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07808 screenB577900Boundary07936 screenB577900Rows07808_07936 :=
  screenB577900Block07808_07872.append screenB577900Block07872_07936

def screenB577900Rows07680_07936 : List CellEndpoint := screenB577900Rows07680_07808++screenB577900Rows07808_07936
theorem screenB577900Block07680_07936 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07680 screenB577900Boundary07936 screenB577900Rows07680_07936 :=
  screenB577900Block07680_07808.append screenB577900Block07808_07936

def screenB577900Rows07936_08000 : List CellEndpoint := screenB577900Rows07936_07968++screenB577900Rows07968_08000
theorem screenB577900Block07936_08000 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07936 screenB577900Boundary08000 screenB577900Rows07936_08000 :=
  screenB577900Block07936_07968.append screenB577900Block07968_08000

def screenB577900Rows08000_08064 : List CellEndpoint := screenB577900Rows08000_08032++screenB577900Rows08032_08064
theorem screenB577900Block08000_08064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08000 screenB577900Boundary08064 screenB577900Rows08000_08064 :=
  screenB577900Block08000_08032.append screenB577900Block08032_08064

def screenB577900Rows07936_08064 : List CellEndpoint := screenB577900Rows07936_08000++screenB577900Rows08000_08064
theorem screenB577900Block07936_08064 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07936 screenB577900Boundary08064 screenB577900Rows07936_08064 :=
  screenB577900Block07936_08000.append screenB577900Block08000_08064

def screenB577900Rows08064_08128 : List CellEndpoint := screenB577900Rows08064_08096++screenB577900Rows08096_08128
theorem screenB577900Block08064_08128 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08064 screenB577900Boundary08128 screenB577900Rows08064_08128 :=
  screenB577900Block08064_08096.append screenB577900Block08096_08128

def screenB577900Rows08128_08192 : List CellEndpoint := screenB577900Rows08128_08160++screenB577900Rows08160_08192
theorem screenB577900Block08128_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08128 screenB577900Boundary08192 screenB577900Rows08128_08192 :=
  screenB577900Block08128_08160.append screenB577900Block08160_08192

def screenB577900Rows08064_08192 : List CellEndpoint := screenB577900Rows08064_08128++screenB577900Rows08128_08192
theorem screenB577900Block08064_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary08064 screenB577900Boundary08192 screenB577900Rows08064_08192 :=
  screenB577900Block08064_08128.append screenB577900Block08128_08192

def screenB577900Rows07936_08192 : List CellEndpoint := screenB577900Rows07936_08064++screenB577900Rows08064_08192
theorem screenB577900Block07936_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07936 screenB577900Boundary08192 screenB577900Rows07936_08192 :=
  screenB577900Block07936_08064.append screenB577900Block08064_08192

def screenB577900Rows07680_08192 : List CellEndpoint := screenB577900Rows07680_07936++screenB577900Rows07936_08192
theorem screenB577900Block07680_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07680 screenB577900Boundary08192 screenB577900Rows07680_08192 :=
  screenB577900Block07680_07936.append screenB577900Block07936_08192

def screenB577900Rows07168_08192 : List CellEndpoint := screenB577900Rows07168_07680++screenB577900Rows07680_08192
theorem screenB577900Block07168_08192 : GridCertificateBlock screenB577900Parameters screenB577900Boundary07168 screenB577900Boundary08192 screenB577900Rows07168_08192 :=
  screenB577900Block07168_07680.append screenB577900Block07680_08192

end V8.RealModel.ScreenGrid
