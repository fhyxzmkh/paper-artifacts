import V8Math.ScreenA387000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA387000Rows05632_05664 : List CellEndpoint := [
  ⟨3935841,4192242⟩,
  ⟨3935755,4192161⟩,
  ⟨3935670,4192081⟩,
  ⟨3935585,4192000⟩,
  ⟨3935500,4191920⟩,
  ⟨3935414,4191839⟩,
  ⟨3935329,4191759⟩,
  ⟨3935244,4191678⟩,
  ⟨3935159,4191598⟩,
  ⟨3935074,4191517⟩,
  ⟨3934988,4191437⟩,
  ⟨3934903,4191357⟩,
  ⟨3934818,4191276⟩,
  ⟨3934733,4191196⟩,
  ⟨3934648,4191115⟩,
  ⟨3934563,4191035⟩,
  ⟨3934478,4190955⟩,
  ⟨3934393,4190874⟩,
  ⟨3934307,4190794⟩,
  ⟨3934222,4190714⟩,
  ⟨3934137,4190633⟩,
  ⟨3934052,4190553⟩,
  ⟨3933967,4190473⟩,
  ⟨3933882,4190393⟩,
  ⟨3933797,4190312⟩,
  ⟨3933712,4190232⟩,
  ⟨3933627,4190152⟩,
  ⟨3933542,4190072⟩,
  ⟨3933457,4189992⟩,
  ⟨3933373,4189911⟩,
  ⟨3933288,4189831⟩,
  ⟨3933203,4189751⟩
]

theorem screenA387000Block05632_05664 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05632 screenA387000Boundary05664 screenA387000Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5632 screenA387000Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05664_05696 : List CellEndpoint := [
  ⟨3933118,4189671⟩,
  ⟨3933033,4189591⟩,
  ⟨3932948,4189511⟩,
  ⟨3932863,4189431⟩,
  ⟨3932778,4189351⟩,
  ⟨3932694,4189271⟩,
  ⟨3932609,4189190⟩,
  ⟨3932524,4189110⟩,
  ⟨3932439,4189030⟩,
  ⟨3932354,4188950⟩,
  ⟨3932270,4188870⟩,
  ⟨3932185,4188790⟩,
  ⟨3932100,4188710⟩,
  ⟨3932016,4188630⟩,
  ⟨3931931,4188550⟩,
  ⟨3931846,4188471⟩,
  ⟨3931761,4188391⟩,
  ⟨3931677,4188311⟩,
  ⟨3931592,4188231⟩,
  ⟨3931508,4188151⟩,
  ⟨3931423,4188071⟩,
  ⟨3931338,4187991⟩,
  ⟨3931254,4187911⟩,
  ⟨3931169,4187831⟩,
  ⟨3931085,4187752⟩,
  ⟨3931000,4187672⟩,
  ⟨3930915,4187592⟩,
  ⟨3930831,4187512⟩,
  ⟨3930746,4187432⟩,
  ⟨3930662,4187353⟩,
  ⟨3930577,4187273⟩,
  ⟨3930493,4187193⟩
]

theorem screenA387000Block05664_05696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05664 screenA387000Boundary05696 screenA387000Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5664 screenA387000Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05696_05728 : List CellEndpoint := [
  ⟨3930408,4187113⟩,
  ⟨3930324,4187034⟩,
  ⟨3930240,4186954⟩,
  ⟨3930155,4186874⟩,
  ⟨3930071,4186795⟩,
  ⟨3929986,4186715⟩,
  ⟨3929902,4186635⟩,
  ⟨3929818,4186556⟩,
  ⟨3929733,4186476⟩,
  ⟨3929649,4186396⟩,
  ⟨3929564,4186317⟩,
  ⟨3929480,4186237⟩,
  ⟨3929396,4186158⟩,
  ⟨3929312,4186078⟩,
  ⟨3929227,4185998⟩,
  ⟨3929143,4185919⟩,
  ⟨3929059,4185839⟩,
  ⟨3928975,4185760⟩,
  ⟨3928890,4185680⟩,
  ⟨3928806,4185601⟩,
  ⟨3928722,4185521⟩,
  ⟨3928638,4185442⟩,
  ⟨3928553,4185363⟩,
  ⟨3928469,4185283⟩,
  ⟨3928385,4185204⟩,
  ⟨3928301,4185124⟩,
  ⟨3928217,4185045⟩,
  ⟨3928133,4184965⟩,
  ⟨3928049,4184886⟩,
  ⟨3927965,4184807⟩,
  ⟨3927881,4184727⟩,
  ⟨3927796,4184648⟩
]

theorem screenA387000Block05696_05728 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05696 screenA387000Boundary05728 screenA387000Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5696 screenA387000Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05728_05760 : List CellEndpoint := [
  ⟨3927712,4184569⟩,
  ⟨3927628,4184489⟩,
  ⟨3927544,4184410⟩,
  ⟨3927460,4184331⟩,
  ⟨3927376,4184251⟩,
  ⟨3927292,4184172⟩,
  ⟨3927208,4184093⟩,
  ⟨3927124,4184014⟩,
  ⟨3927041,4183935⟩,
  ⟨3926957,4183855⟩,
  ⟨3926873,4183776⟩,
  ⟨3926789,4183697⟩,
  ⟨3926705,4183618⟩,
  ⟨3926621,4183539⟩,
  ⟨3926537,4183459⟩,
  ⟨3926453,4183380⟩,
  ⟨3926369,4183301⟩,
  ⟨3926286,4183222⟩,
  ⟨3926202,4183143⟩,
  ⟨3926118,4183064⟩,
  ⟨3926034,4182985⟩,
  ⟨3925950,4182906⟩,
  ⟨3925867,4182827⟩,
  ⟨3925783,4182748⟩,
  ⟨3925699,4182669⟩,
  ⟨3925616,4182590⟩,
  ⟨3925532,4182511⟩,
  ⟨3925448,4182432⟩,
  ⟨3925364,4182353⟩,
  ⟨3925281,4182274⟩,
  ⟨3925197,4182195⟩,
  ⟨3925113,4182116⟩
]

theorem screenA387000Block05728_05760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05728 screenA387000Boundary05760 screenA387000Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5728 screenA387000Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05760_05792 : List CellEndpoint := [
  ⟨3925030,4182037⟩,
  ⟨3924946,4181958⟩,
  ⟨3924863,4181879⟩,
  ⟨3924779,4181800⟩,
  ⟨3924695,4181721⟩,
  ⟨3924612,4181642⟩,
  ⟨3924528,4181563⟩,
  ⟨3924445,4181485⟩,
  ⟨3924361,4181406⟩,
  ⟨3924278,4181327⟩,
  ⟨3924194,4181248⟩,
  ⟨3924111,4181169⟩,
  ⟨3924027,4181091⟩,
  ⟨3923944,4181012⟩,
  ⟨3923860,4180933⟩,
  ⟨3923777,4180854⟩,
  ⟨3923693,4180776⟩,
  ⟨3923610,4180697⟩,
  ⟨3923527,4180618⟩,
  ⟨3923443,4180539⟩,
  ⟨3923360,4180461⟩,
  ⟨3923276,4180382⟩,
  ⟨3923193,4180303⟩,
  ⟨3923110,4180225⟩,
  ⟨3923026,4180146⟩,
  ⟨3922943,4180067⟩,
  ⟨3922860,4179989⟩,
  ⟨3922777,4179910⟩,
  ⟨3922693,4179832⟩,
  ⟨3922610,4179753⟩,
  ⟨3922527,4179675⟩,
  ⟨3922444,4179596⟩
]

theorem screenA387000Block05760_05792 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05760 screenA387000Boundary05792 screenA387000Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5760 screenA387000Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05792_05824 : List CellEndpoint := [
  ⟨3922360,4179517⟩,
  ⟨3922277,4179439⟩,
  ⟨3922194,4179360⟩,
  ⟨3922111,4179282⟩,
  ⟨3922028,4179203⟩,
  ⟨3921944,4179125⟩,
  ⟨3921861,4179047⟩,
  ⟨3921778,4178968⟩,
  ⟨3921695,4178890⟩,
  ⟨3921612,4178811⟩,
  ⟨3921529,4178733⟩,
  ⟨3921446,4178654⟩,
  ⟨3921363,4178576⟩,
  ⟨3921280,4178498⟩,
  ⟨3921196,4178419⟩,
  ⟨3921113,4178341⟩,
  ⟨3921030,4178263⟩,
  ⟨3920947,4178184⟩,
  ⟨3920864,4178106⟩,
  ⟨3920781,4178028⟩,
  ⟨3920698,4177949⟩,
  ⟨3920615,4177871⟩,
  ⟨3920533,4177793⟩,
  ⟨3920450,4177714⟩,
  ⟨3920367,4177636⟩,
  ⟨3920284,4177558⟩,
  ⟨3920201,4177480⟩,
  ⟨3920118,4177402⟩,
  ⟨3920035,4177323⟩,
  ⟨3919952,4177245⟩,
  ⟨3919869,4177167⟩,
  ⟨3919787,4177089⟩
]

theorem screenA387000Block05792_05824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05792 screenA387000Boundary05824 screenA387000Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5792 screenA387000Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05824_05856 : List CellEndpoint := [
  ⟨3919704,4177011⟩,
  ⟨3919621,4176933⟩,
  ⟨3919538,4176854⟩,
  ⟨3919455,4176776⟩,
  ⟨3919373,4176698⟩,
  ⟨3919290,4176620⟩,
  ⟨3919207,4176542⟩,
  ⟨3919124,4176464⟩,
  ⟨3919042,4176386⟩,
  ⟨3918959,4176308⟩,
  ⟨3918876,4176230⟩,
  ⟨3918794,4176152⟩,
  ⟨3918711,4176074⟩,
  ⟨3918628,4175996⟩,
  ⟨3918546,4175918⟩,
  ⟨3918463,4175840⟩,
  ⟨3918380,4175762⟩,
  ⟨3918298,4175684⟩,
  ⟨3918215,4175606⟩,
  ⟨3918133,4175528⟩,
  ⟨3918050,4175450⟩,
  ⟨3917967,4175372⟩,
  ⟨3917885,4175294⟩,
  ⟨3917802,4175217⟩,
  ⟨3917720,4175139⟩,
  ⟨3917637,4175061⟩,
  ⟨3917555,4174983⟩,
  ⟨3917472,4174905⟩,
  ⟨3917390,4174827⟩,
  ⟨3917307,4174750⟩,
  ⟨3917225,4174672⟩,
  ⟨3917143,4174594⟩
]

theorem screenA387000Block05824_05856 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05824 screenA387000Boundary05856 screenA387000Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5824 screenA387000Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05856_05888 : List CellEndpoint := [
  ⟨3917060,4174516⟩,
  ⟨3916978,4174439⟩,
  ⟨3916895,4174361⟩,
  ⟨3916813,4174283⟩,
  ⟨3916731,4174205⟩,
  ⟨3916648,4174128⟩,
  ⟨3916566,4174050⟩,
  ⟨3916484,4173972⟩,
  ⟨3916401,4173895⟩,
  ⟨3916319,4173817⟩,
  ⟨3916237,4173739⟩,
  ⟨3916154,4173662⟩,
  ⟨3916072,4173584⟩,
  ⟨3915990,4173506⟩,
  ⟨3915908,4173429⟩,
  ⟨3915825,4173351⟩,
  ⟨3915743,4173274⟩,
  ⟨3915661,4173196⟩,
  ⟨3915579,4173119⟩,
  ⟨3915496,4173041⟩,
  ⟨3915414,4172964⟩,
  ⟨3915332,4172886⟩,
  ⟨3915250,4172809⟩,
  ⟨3915168,4172731⟩,
  ⟨3915086,4172654⟩,
  ⟨3915004,4172576⟩,
  ⟨3914922,4172499⟩,
  ⟨3914839,4172421⟩,
  ⟨3914757,4172344⟩,
  ⟨3914675,4172266⟩,
  ⟨3914593,4172189⟩,
  ⟨3914511,4172112⟩
]

theorem screenA387000Block05856_05888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05856 screenA387000Boundary05888 screenA387000Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5856 screenA387000Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05888_05920 : List CellEndpoint := [
  ⟨3914429,4172034⟩,
  ⟨3914347,4171957⟩,
  ⟨3914265,4171879⟩,
  ⟨3914183,4171802⟩,
  ⟨3914101,4171725⟩,
  ⟨3914019,4171647⟩,
  ⟨3913937,4171570⟩,
  ⟨3913855,4171493⟩,
  ⟨3913773,4171416⟩,
  ⟨3913692,4171338⟩,
  ⟨3913610,4171261⟩,
  ⟨3913528,4171184⟩,
  ⟨3913446,4171107⟩,
  ⟨3913364,4171029⟩,
  ⟨3913282,4170952⟩,
  ⟨3913200,4170875⟩,
  ⟨3913118,4170798⟩,
  ⟨3913037,4170720⟩,
  ⟨3912955,4170643⟩,
  ⟨3912873,4170566⟩,
  ⟨3912791,4170489⟩,
  ⟨3912710,4170412⟩,
  ⟨3912628,4170335⟩,
  ⟨3912546,4170258⟩,
  ⟨3912464,4170181⟩,
  ⟨3912383,4170103⟩,
  ⟨3912301,4170026⟩,
  ⟨3912219,4169949⟩,
  ⟨3912137,4169872⟩,
  ⟨3912056,4169795⟩,
  ⟨3911974,4169718⟩,
  ⟨3911893,4169641⟩
]

theorem screenA387000Block05888_05920 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05888 screenA387000Boundary05920 screenA387000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5888 screenA387000Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05920_05952 : List CellEndpoint := [
  ⟨3911811,4169564⟩,
  ⟨3911729,4169487⟩,
  ⟨3911648,4169410⟩,
  ⟨3911566,4169333⟩,
  ⟨3911484,4169256⟩,
  ⟨3911403,4169179⟩,
  ⟨3911321,4169102⟩,
  ⟨3911240,4169025⟩,
  ⟨3911158,4168949⟩,
  ⟨3911077,4168872⟩,
  ⟨3910995,4168795⟩,
  ⟨3910914,4168718⟩,
  ⟨3910832,4168641⟩,
  ⟨3910751,4168564⟩,
  ⟨3910669,4168487⟩,
  ⟨3910588,4168410⟩,
  ⟨3910506,4168334⟩,
  ⟨3910425,4168257⟩,
  ⟨3910344,4168180⟩,
  ⟨3910262,4168103⟩,
  ⟨3910181,4168027⟩,
  ⟨3910099,4167950⟩,
  ⟨3910018,4167873⟩,
  ⟨3909937,4167796⟩,
  ⟨3909855,4167720⟩,
  ⟨3909774,4167643⟩,
  ⟨3909693,4167566⟩,
  ⟨3909611,4167489⟩,
  ⟨3909530,4167413⟩,
  ⟨3909449,4167336⟩,
  ⟨3909368,4167259⟩,
  ⟨3909286,4167183⟩
]

theorem screenA387000Block05920_05952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05920 screenA387000Boundary05952 screenA387000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5920 screenA387000Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05952_05984 : List CellEndpoint := [
  ⟨3909205,4167106⟩,
  ⟨3909124,4167030⟩,
  ⟨3909043,4166953⟩,
  ⟨3908961,4166876⟩,
  ⟨3908880,4166800⟩,
  ⟨3908799,4166723⟩,
  ⟨3908718,4166647⟩,
  ⟨3908637,4166570⟩,
  ⟨3908555,4166493⟩,
  ⟨3908474,4166417⟩,
  ⟨3908393,4166340⟩,
  ⟨3908312,4166264⟩,
  ⟨3908231,4166187⟩,
  ⟨3908150,4166111⟩,
  ⟨3908069,4166034⟩,
  ⟨3907988,4165958⟩,
  ⟨3907907,4165882⟩,
  ⟨3907826,4165805⟩,
  ⟨3907745,4165729⟩,
  ⟨3907664,4165652⟩,
  ⟨3907583,4165576⟩,
  ⟨3907502,4165500⟩,
  ⟨3907421,4165423⟩,
  ⟨3907340,4165347⟩,
  ⟨3907259,4165270⟩,
  ⟨3907178,4165194⟩,
  ⟨3907097,4165118⟩,
  ⟨3907016,4165041⟩,
  ⟨3906935,4164965⟩,
  ⟨3906854,4164889⟩,
  ⟨3906773,4164813⟩,
  ⟨3906692,4164736⟩
]

theorem screenA387000Block05952_05984 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05952 screenA387000Boundary05984 screenA387000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5952 screenA387000Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05984_06016 : List CellEndpoint := [
  ⟨3906611,4164660⟩,
  ⟨3906531,4164584⟩,
  ⟨3906450,4164507⟩,
  ⟨3906369,4164431⟩,
  ⟨3906288,4164355⟩,
  ⟨3906207,4164279⟩,
  ⟨3906127,4164203⟩,
  ⟨3906046,4164126⟩,
  ⟨3905965,4164050⟩,
  ⟨3905884,4163974⟩,
  ⟨3905804,4163898⟩,
  ⟨3905723,4163822⟩,
  ⟨3905642,4163746⟩,
  ⟨3905561,4163670⟩,
  ⟨3905481,4163594⟩,
  ⟨3905400,4163517⟩,
  ⟨3905319,4163441⟩,
  ⟨3905239,4163365⟩,
  ⟨3905158,4163289⟩,
  ⟨3905077,4163213⟩,
  ⟨3904997,4163137⟩,
  ⟨3904916,4163061⟩,
  ⟨3904836,4162985⟩,
  ⟨3904755,4162909⟩,
  ⟨3904674,4162833⟩,
  ⟨3904594,4162757⟩,
  ⟨3904513,4162681⟩,
  ⟨3904433,4162605⟩,
  ⟨3904352,4162529⟩,
  ⟨3904272,4162453⟩,
  ⟨3904191,4162377⟩,
  ⟨3904111,4162301⟩
]

theorem screenA387000Block05984_06016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05984 screenA387000Boundary06016 screenA387000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 5984 screenA387000Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06016_06048 : List CellEndpoint := [
  ⟨3904030,4162226⟩,
  ⟨3903950,4162150⟩,
  ⟨3903869,4162074⟩,
  ⟨3903789,4161998⟩,
  ⟨3903708,4161922⟩,
  ⟨3903628,4161846⟩,
  ⟨3903547,4161770⟩,
  ⟨3903467,4161695⟩,
  ⟨3903387,4161619⟩,
  ⟨3903306,4161543⟩,
  ⟨3903226,4161467⟩,
  ⟨3903146,4161391⟩,
  ⟨3903065,4161316⟩,
  ⟨3902985,4161240⟩,
  ⟨3902905,4161164⟩,
  ⟨3902824,4161088⟩,
  ⟨3902744,4161013⟩,
  ⟨3902664,4160937⟩,
  ⟨3902583,4160861⟩,
  ⟨3902503,4160786⟩,
  ⟨3902423,4160710⟩,
  ⟨3902343,4160634⟩,
  ⟨3902263,4160559⟩,
  ⟨3902182,4160483⟩,
  ⟨3902102,4160407⟩,
  ⟨3902022,4160332⟩,
  ⟨3901942,4160256⟩,
  ⟨3901862,4160181⟩,
  ⟨3901781,4160105⟩,
  ⟨3901701,4160029⟩,
  ⟨3901621,4159954⟩,
  ⟨3901541,4159878⟩
]

theorem screenA387000Block06016_06048 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06016 screenA387000Boundary06048 screenA387000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6016 screenA387000Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06048_06080 : List CellEndpoint := [
  ⟨3901461,4159803⟩,
  ⟨3901381,4159727⟩,
  ⟨3901301,4159652⟩,
  ⟨3901221,4159576⟩,
  ⟨3901141,4159501⟩,
  ⟨3901061,4159425⟩,
  ⟨3900981,4159350⟩,
  ⟨3900900,4159274⟩,
  ⟨3900820,4159199⟩,
  ⟨3900740,4159123⟩,
  ⟨3900660,4159048⟩,
  ⟨3900580,4158973⟩,
  ⟨3900501,4158897⟩,
  ⟨3900421,4158822⟩,
  ⟨3900341,4158746⟩,
  ⟨3900261,4158671⟩,
  ⟨3900181,4158596⟩,
  ⟨3900101,4158520⟩,
  ⟨3900021,4158445⟩,
  ⟨3899941,4158370⟩,
  ⟨3899861,4158294⟩,
  ⟨3899781,4158219⟩,
  ⟨3899701,4158144⟩,
  ⟨3899622,4158069⟩,
  ⟨3899542,4157993⟩,
  ⟨3899462,4157918⟩,
  ⟨3899382,4157843⟩,
  ⟨3899302,4157768⟩,
  ⟨3899223,4157692⟩,
  ⟨3899143,4157617⟩,
  ⟨3899063,4157542⟩,
  ⟨3898983,4157467⟩
]

theorem screenA387000Block06048_06080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06048 screenA387000Boundary06080 screenA387000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6048 screenA387000Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06080_06112 : List CellEndpoint := [
  ⟨3898904,4157392⟩,
  ⟨3898824,4157316⟩,
  ⟨3898744,4157241⟩,
  ⟨3898664,4157166⟩,
  ⟨3898585,4157091⟩,
  ⟨3898505,4157016⟩,
  ⟨3898425,4156941⟩,
  ⟨3898346,4156866⟩,
  ⟨3898266,4156791⟩,
  ⟨3898186,4156715⟩,
  ⟨3898107,4156640⟩,
  ⟨3898027,4156565⟩,
  ⟨3897948,4156490⟩,
  ⟨3897868,4156415⟩,
  ⟨3897788,4156340⟩,
  ⟨3897709,4156265⟩,
  ⟨3897629,4156190⟩,
  ⟨3897550,4156115⟩,
  ⟨3897470,4156040⟩,
  ⟨3897391,4155965⟩,
  ⟨3897311,4155890⟩,
  ⟨3897232,4155815⟩,
  ⟨3897152,4155740⟩,
  ⟨3897073,4155666⟩,
  ⟨3896993,4155591⟩,
  ⟨3896914,4155516⟩,
  ⟨3896834,4155441⟩,
  ⟨3896755,4155366⟩,
  ⟨3896676,4155291⟩,
  ⟨3896596,4155216⟩,
  ⟨3896517,4155141⟩,
  ⟨3896437,4155067⟩
]

theorem screenA387000Block06080_06112 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06080 screenA387000Boundary06112 screenA387000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6080 screenA387000Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows06112_06144 : List CellEndpoint := [
  ⟨3896358,4154992⟩,
  ⟨3896279,4154917⟩,
  ⟨3896199,4154842⟩,
  ⟨3896120,4154767⟩,
  ⟨3896041,4154693⟩,
  ⟨3895961,4154618⟩,
  ⟨3895882,4154543⟩,
  ⟨3895803,4154468⟩,
  ⟨3895724,4154394⟩,
  ⟨3895644,4154319⟩,
  ⟨3895565,4154244⟩,
  ⟨3895486,4154169⟩,
  ⟨3895407,4154095⟩,
  ⟨3895327,4154020⟩,
  ⟨3895248,4153945⟩,
  ⟨3895169,4153871⟩,
  ⟨3895090,4153796⟩,
  ⟨3895011,4153721⟩,
  ⟨3894931,4153647⟩,
  ⟨3894852,4153572⟩,
  ⟨3894773,4153498⟩,
  ⟨3894694,4153423⟩,
  ⟨3894615,4153348⟩,
  ⟨3894536,4153274⟩,
  ⟨3894457,4153199⟩,
  ⟨3894378,4153125⟩,
  ⟨3894299,4153050⟩,
  ⟨3894219,4152976⟩,
  ⟨3894140,4152901⟩,
  ⟨3894061,4152827⟩,
  ⟨3893982,4152752⟩,
  ⟨3893903,4152678⟩
]

theorem screenA387000Block06112_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06112 screenA387000Boundary06144 screenA387000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 310000 150 138 2100000 6112 screenA387000Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA387000Rows05632_05696 : List CellEndpoint := screenA387000Rows05632_05664++screenA387000Rows05664_05696
theorem screenA387000Block05632_05696 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05632 screenA387000Boundary05696 screenA387000Rows05632_05696 :=
  screenA387000Block05632_05664.append screenA387000Block05664_05696

def screenA387000Rows05696_05760 : List CellEndpoint := screenA387000Rows05696_05728++screenA387000Rows05728_05760
theorem screenA387000Block05696_05760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05696 screenA387000Boundary05760 screenA387000Rows05696_05760 :=
  screenA387000Block05696_05728.append screenA387000Block05728_05760

def screenA387000Rows05632_05760 : List CellEndpoint := screenA387000Rows05632_05696++screenA387000Rows05696_05760
theorem screenA387000Block05632_05760 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05632 screenA387000Boundary05760 screenA387000Rows05632_05760 :=
  screenA387000Block05632_05696.append screenA387000Block05696_05760

def screenA387000Rows05760_05824 : List CellEndpoint := screenA387000Rows05760_05792++screenA387000Rows05792_05824
theorem screenA387000Block05760_05824 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05760 screenA387000Boundary05824 screenA387000Rows05760_05824 :=
  screenA387000Block05760_05792.append screenA387000Block05792_05824

def screenA387000Rows05824_05888 : List CellEndpoint := screenA387000Rows05824_05856++screenA387000Rows05856_05888
theorem screenA387000Block05824_05888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05824 screenA387000Boundary05888 screenA387000Rows05824_05888 :=
  screenA387000Block05824_05856.append screenA387000Block05856_05888

def screenA387000Rows05760_05888 : List CellEndpoint := screenA387000Rows05760_05824++screenA387000Rows05824_05888
theorem screenA387000Block05760_05888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05760 screenA387000Boundary05888 screenA387000Rows05760_05888 :=
  screenA387000Block05760_05824.append screenA387000Block05824_05888

def screenA387000Rows05632_05888 : List CellEndpoint := screenA387000Rows05632_05760++screenA387000Rows05760_05888
theorem screenA387000Block05632_05888 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05632 screenA387000Boundary05888 screenA387000Rows05632_05888 :=
  screenA387000Block05632_05760.append screenA387000Block05760_05888

def screenA387000Rows05888_05952 : List CellEndpoint := screenA387000Rows05888_05920++screenA387000Rows05920_05952
theorem screenA387000Block05888_05952 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05888 screenA387000Boundary05952 screenA387000Rows05888_05952 :=
  screenA387000Block05888_05920.append screenA387000Block05920_05952

def screenA387000Rows05952_06016 : List CellEndpoint := screenA387000Rows05952_05984++screenA387000Rows05984_06016
theorem screenA387000Block05952_06016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05952 screenA387000Boundary06016 screenA387000Rows05952_06016 :=
  screenA387000Block05952_05984.append screenA387000Block05984_06016

def screenA387000Rows05888_06016 : List CellEndpoint := screenA387000Rows05888_05952++screenA387000Rows05952_06016
theorem screenA387000Block05888_06016 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05888 screenA387000Boundary06016 screenA387000Rows05888_06016 :=
  screenA387000Block05888_05952.append screenA387000Block05952_06016

def screenA387000Rows06016_06080 : List CellEndpoint := screenA387000Rows06016_06048++screenA387000Rows06048_06080
theorem screenA387000Block06016_06080 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06016 screenA387000Boundary06080 screenA387000Rows06016_06080 :=
  screenA387000Block06016_06048.append screenA387000Block06048_06080

def screenA387000Rows06080_06144 : List CellEndpoint := screenA387000Rows06080_06112++screenA387000Rows06112_06144
theorem screenA387000Block06080_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06080 screenA387000Boundary06144 screenA387000Rows06080_06144 :=
  screenA387000Block06080_06112.append screenA387000Block06112_06144

def screenA387000Rows06016_06144 : List CellEndpoint := screenA387000Rows06016_06080++screenA387000Rows06080_06144
theorem screenA387000Block06016_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary06016 screenA387000Boundary06144 screenA387000Rows06016_06144 :=
  screenA387000Block06016_06080.append screenA387000Block06080_06144

def screenA387000Rows05888_06144 : List CellEndpoint := screenA387000Rows05888_06016++screenA387000Rows06016_06144
theorem screenA387000Block05888_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05888 screenA387000Boundary06144 screenA387000Rows05888_06144 :=
  screenA387000Block05888_06016.append screenA387000Block06016_06144

def screenA387000Rows05632_06144 : List CellEndpoint := screenA387000Rows05632_05888++screenA387000Rows05888_06144
theorem screenA387000Block05632_06144 : GridCertificateBlock screenA387000Parameters screenA387000Boundary05632 screenA387000Boundary06144 screenA387000Rows05632_06144 :=
  screenA387000Block05632_05888.append screenA387000Block05888_06144

end V8.RealModel.ScreenGrid
