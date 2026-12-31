import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows08704_08736 : List CellEndpoint := [
  ⟨3644977,3918998⟩,
  ⟨3644917,3918943⟩,
  ⟨3644858,3918888⟩,
  ⟨3644798,3918832⟩,
  ⟨3644739,3918777⟩,
  ⟨3644679,3918722⟩,
  ⟨3644620,3918666⟩,
  ⟨3644560,3918611⟩,
  ⟨3644501,3918555⟩,
  ⟨3644441,3918500⟩,
  ⟨3644382,3918445⟩,
  ⟨3644322,3918389⟩,
  ⟨3644263,3918334⟩,
  ⟨3644204,3918279⟩,
  ⟨3644144,3918223⟩,
  ⟨3644085,3918168⟩,
  ⟨3644025,3918113⟩,
  ⟨3643966,3918058⟩,
  ⟨3643907,3918002⟩,
  ⟨3643847,3917947⟩,
  ⟨3643788,3917892⟩,
  ⟨3643728,3917836⟩,
  ⟨3643669,3917781⟩,
  ⟨3643610,3917726⟩,
  ⟨3643550,3917671⟩,
  ⟨3643491,3917615⟩,
  ⟨3643432,3917560⟩,
  ⟨3643372,3917505⟩,
  ⟨3643313,3917450⟩,
  ⟨3643254,3917394⟩,
  ⟨3643194,3917339⟩,
  ⟨3643135,3917284⟩
]

theorem screenA294200Block08704_08736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08704 screenA294200Boundary08736 screenA294200Rows08704_08736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8704 screenA294200Rows08704_08736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08736_08768 : List CellEndpoint := [
  ⟨3643076,3917229⟩,
  ⟨3643016,3917174⟩,
  ⟨3642957,3917118⟩,
  ⟨3642898,3917063⟩,
  ⟨3642838,3917008⟩,
  ⟨3642779,3916953⟩,
  ⟨3642720,3916898⟩,
  ⟨3642660,3916842⟩,
  ⟨3642601,3916787⟩,
  ⟨3642542,3916732⟩,
  ⟨3642483,3916677⟩,
  ⟨3642423,3916622⟩,
  ⟨3642364,3916567⟩,
  ⟨3642305,3916512⟩,
  ⟨3642246,3916456⟩,
  ⟨3642186,3916401⟩,
  ⟨3642127,3916346⟩,
  ⟨3642068,3916291⟩,
  ⟨3642009,3916236⟩,
  ⟨3641950,3916181⟩,
  ⟨3641890,3916126⟩,
  ⟨3641831,3916071⟩,
  ⟨3641772,3916016⟩,
  ⟨3641713,3915961⟩,
  ⟨3641654,3915905⟩,
  ⟨3641594,3915850⟩,
  ⟨3641535,3915795⟩,
  ⟨3641476,3915740⟩,
  ⟨3641417,3915685⟩,
  ⟨3641358,3915630⟩,
  ⟨3641299,3915575⟩,
  ⟨3641240,3915520⟩
]

theorem screenA294200Block08736_08768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08736 screenA294200Boundary08768 screenA294200Rows08736_08768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8736 screenA294200Rows08736_08768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08768_08800 : List CellEndpoint := [
  ⟨3641180,3915465⟩,
  ⟨3641121,3915410⟩,
  ⟨3641062,3915355⟩,
  ⟨3641003,3915300⟩,
  ⟨3640944,3915245⟩,
  ⟨3640885,3915190⟩,
  ⟨3640826,3915135⟩,
  ⟨3640767,3915080⟩,
  ⟨3640708,3915025⟩,
  ⟨3640649,3914970⟩,
  ⟨3640589,3914915⟩,
  ⟨3640530,3914860⟩,
  ⟨3640471,3914805⟩,
  ⟨3640412,3914750⟩,
  ⟨3640353,3914695⟩,
  ⟨3640294,3914640⟩,
  ⟨3640235,3914585⟩,
  ⟨3640176,3914530⟩,
  ⟨3640117,3914475⟩,
  ⟨3640058,3914420⟩,
  ⟨3639999,3914366⟩,
  ⟨3639940,3914311⟩,
  ⟨3639881,3914256⟩,
  ⟨3639822,3914201⟩,
  ⟨3639763,3914146⟩,
  ⟨3639704,3914091⟩,
  ⟨3639645,3914036⟩,
  ⟨3639586,3913981⟩,
  ⟨3639527,3913926⟩,
  ⟨3639468,3913871⟩,
  ⟨3639409,3913817⟩,
  ⟨3639350,3913762⟩
]

theorem screenA294200Block08768_08800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08768 screenA294200Boundary08800 screenA294200Rows08768_08800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8768 screenA294200Rows08768_08800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08800_08832 : List CellEndpoint := [
  ⟨3639291,3913707⟩,
  ⟨3639232,3913652⟩,
  ⟨3639173,3913597⟩,
  ⟨3639114,3913542⟩,
  ⟨3639056,3913488⟩,
  ⟨3638997,3913433⟩,
  ⟨3638938,3913378⟩,
  ⟨3638879,3913323⟩,
  ⟨3638820,3913268⟩,
  ⟨3638761,3913213⟩,
  ⟨3638702,3913159⟩,
  ⟨3638643,3913104⟩,
  ⟨3638584,3913049⟩,
  ⟨3638525,3912994⟩,
  ⟨3638467,3912940⟩,
  ⟨3638408,3912885⟩,
  ⟨3638349,3912830⟩,
  ⟨3638290,3912775⟩,
  ⟨3638231,3912720⟩,
  ⟨3638172,3912666⟩,
  ⟨3638113,3912611⟩,
  ⟨3638055,3912556⟩,
  ⟨3637996,3912502⟩,
  ⟨3637937,3912447⟩,
  ⟨3637878,3912392⟩,
  ⟨3637819,3912337⟩,
  ⟨3637761,3912283⟩,
  ⟨3637702,3912228⟩,
  ⟨3637643,3912173⟩,
  ⟨3637584,3912119⟩,
  ⟨3637525,3912064⟩,
  ⟨3637467,3912009⟩
]

theorem screenA294200Block08800_08832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08800 screenA294200Boundary08832 screenA294200Rows08800_08832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8800 screenA294200Rows08800_08832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08832_08864 : List CellEndpoint := [
  ⟨3637408,3911954⟩,
  ⟨3637349,3911900⟩,
  ⟨3637290,3911845⟩,
  ⟨3637231,3911790⟩,
  ⟨3637173,3911736⟩,
  ⟨3637114,3911681⟩,
  ⟨3637055,3911627⟩,
  ⟨3636996,3911572⟩,
  ⟨3636938,3911517⟩,
  ⟨3636879,3911463⟩,
  ⟨3636820,3911408⟩,
  ⟨3636761,3911353⟩,
  ⟨3636703,3911299⟩,
  ⟨3636644,3911244⟩,
  ⟨3636585,3911190⟩,
  ⟨3636527,3911135⟩,
  ⟨3636468,3911080⟩,
  ⟨3636409,3911026⟩,
  ⟨3636351,3910971⟩,
  ⟨3636292,3910917⟩,
  ⟨3636233,3910862⟩,
  ⟨3636175,3910808⟩,
  ⟨3636116,3910753⟩,
  ⟨3636057,3910698⟩,
  ⟨3635999,3910644⟩,
  ⟨3635940,3910589⟩,
  ⟨3635881,3910535⟩,
  ⟨3635823,3910480⟩,
  ⟨3635764,3910426⟩,
  ⟨3635705,3910371⟩,
  ⟨3635647,3910317⟩,
  ⟨3635588,3910262⟩
]

theorem screenA294200Block08832_08864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08832 screenA294200Boundary08864 screenA294200Rows08832_08864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8832 screenA294200Rows08832_08864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08864_08896 : List CellEndpoint := [
  ⟨3635530,3910208⟩,
  ⟨3635471,3910153⟩,
  ⟨3635412,3910099⟩,
  ⟨3635354,3910044⟩,
  ⟨3635295,3909990⟩,
  ⟨3635237,3909935⟩,
  ⟨3635178,3909881⟩,
  ⟨3635120,3909826⟩,
  ⟨3635061,3909772⟩,
  ⟨3635003,3909717⟩,
  ⟨3634944,3909663⟩,
  ⟨3634885,3909609⟩,
  ⟨3634827,3909554⟩,
  ⟨3634768,3909500⟩,
  ⟨3634710,3909445⟩,
  ⟨3634651,3909391⟩,
  ⟨3634593,3909336⟩,
  ⟨3634534,3909282⟩,
  ⟨3634476,3909228⟩,
  ⟨3634417,3909173⟩,
  ⟨3634359,3909119⟩,
  ⟨3634300,3909064⟩,
  ⟨3634242,3909010⟩,
  ⟨3634183,3908956⟩,
  ⟨3634125,3908901⟩,
  ⟨3634067,3908847⟩,
  ⟨3634008,3908793⟩,
  ⟨3633950,3908738⟩,
  ⟨3633891,3908684⟩,
  ⟨3633833,3908630⟩,
  ⟨3633774,3908575⟩,
  ⟨3633716,3908521⟩
]

theorem screenA294200Block08864_08896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08864 screenA294200Boundary08896 screenA294200Rows08864_08896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8864 screenA294200Rows08864_08896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08896_08928 : List CellEndpoint := [
  ⟨3633657,3908467⟩,
  ⟨3633599,3908412⟩,
  ⟨3633541,3908358⟩,
  ⟨3633482,3908304⟩,
  ⟨3633424,3908249⟩,
  ⟨3633365,3908195⟩,
  ⟨3633307,3908141⟩,
  ⟨3633249,3908086⟩,
  ⟨3633190,3908032⟩,
  ⟨3633132,3907978⟩,
  ⟨3633074,3907924⟩,
  ⟨3633015,3907869⟩,
  ⟨3632957,3907815⟩,
  ⟨3632899,3907761⟩,
  ⟨3632840,3907706⟩,
  ⟨3632782,3907652⟩,
  ⟨3632724,3907598⟩,
  ⟨3632665,3907544⟩,
  ⟨3632607,3907490⟩,
  ⟨3632549,3907435⟩,
  ⟨3632490,3907381⟩,
  ⟨3632432,3907327⟩,
  ⟨3632374,3907273⟩,
  ⟨3632315,3907218⟩,
  ⟨3632257,3907164⟩,
  ⟨3632199,3907110⟩,
  ⟨3632141,3907056⟩,
  ⟨3632082,3907002⟩,
  ⟨3632024,3906948⟩,
  ⟨3631966,3906893⟩,
  ⟨3631908,3906839⟩,
  ⟨3631849,3906785⟩
]

theorem screenA294200Block08896_08928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08896 screenA294200Boundary08928 screenA294200Rows08896_08928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8896 screenA294200Rows08896_08928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08928_08960 : List CellEndpoint := [
  ⟨3631791,3906731⟩,
  ⟨3631733,3906677⟩,
  ⟨3631675,3906623⟩,
  ⟨3631616,3906568⟩,
  ⟨3631558,3906514⟩,
  ⟨3631500,3906460⟩,
  ⟨3631442,3906406⟩,
  ⟨3631384,3906352⟩,
  ⟨3631325,3906298⟩,
  ⟨3631267,3906244⟩,
  ⟨3631209,3906190⟩,
  ⟨3631151,3906136⟩,
  ⟨3631093,3906081⟩,
  ⟨3631034,3906027⟩,
  ⟨3630976,3905973⟩,
  ⟨3630918,3905919⟩,
  ⟨3630860,3905865⟩,
  ⟨3630802,3905811⟩,
  ⟨3630744,3905757⟩,
  ⟨3630685,3905703⟩,
  ⟨3630627,3905649⟩,
  ⟨3630569,3905595⟩,
  ⟨3630511,3905541⟩,
  ⟨3630453,3905487⟩,
  ⟨3630395,3905433⟩,
  ⟨3630337,3905379⟩,
  ⟨3630279,3905325⟩,
  ⟨3630220,3905271⟩,
  ⟨3630162,3905217⟩,
  ⟨3630104,3905163⟩,
  ⟨3630046,3905109⟩,
  ⟨3629988,3905055⟩
]

theorem screenA294200Block08928_08960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08928 screenA294200Boundary08960 screenA294200Rows08928_08960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8928 screenA294200Rows08928_08960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08960_08992 : List CellEndpoint := [
  ⟨3629930,3905001⟩,
  ⟨3629872,3904947⟩,
  ⟨3629814,3904893⟩,
  ⟨3629756,3904839⟩,
  ⟨3629698,3904785⟩,
  ⟨3629640,3904731⟩,
  ⟨3629582,3904677⟩,
  ⟨3629524,3904623⟩,
  ⟨3629466,3904569⟩,
  ⟨3629408,3904515⟩,
  ⟨3629350,3904461⟩,
  ⟨3629292,3904407⟩,
  ⟨3629233,3904353⟩,
  ⟨3629175,3904299⟩,
  ⟨3629117,3904246⟩,
  ⟨3629059,3904192⟩,
  ⟨3629001,3904138⟩,
  ⟨3628944,3904084⟩,
  ⟨3628886,3904030⟩,
  ⟨3628828,3903976⟩,
  ⟨3628770,3903922⟩,
  ⟨3628712,3903868⟩,
  ⟨3628654,3903815⟩,
  ⟨3628596,3903761⟩,
  ⟨3628538,3903707⟩,
  ⟨3628480,3903653⟩,
  ⟨3628422,3903599⟩,
  ⟨3628364,3903545⟩,
  ⟨3628306,3903491⟩,
  ⟨3628248,3903438⟩,
  ⟨3628190,3903384⟩,
  ⟨3628132,3903330⟩
]

theorem screenA294200Block08960_08992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08960 screenA294200Boundary08992 screenA294200Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8960 screenA294200Rows08960_08992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08992_09024 : List CellEndpoint := [
  ⟨3628074,3903276⟩,
  ⟨3628016,3903222⟩,
  ⟨3627959,3903169⟩,
  ⟨3627901,3903115⟩,
  ⟨3627843,3903061⟩,
  ⟨3627785,3903007⟩,
  ⟨3627727,3902953⟩,
  ⟨3627669,3902900⟩,
  ⟨3627611,3902846⟩,
  ⟨3627554,3902792⟩,
  ⟨3627496,3902738⟩,
  ⟨3627438,3902685⟩,
  ⟨3627380,3902631⟩,
  ⟨3627322,3902577⟩,
  ⟨3627264,3902523⟩,
  ⟨3627207,3902470⟩,
  ⟨3627149,3902416⟩,
  ⟨3627091,3902362⟩,
  ⟨3627033,3902308⟩,
  ⟨3626975,3902255⟩,
  ⟨3626918,3902201⟩,
  ⟨3626860,3902147⟩,
  ⟨3626802,3902094⟩,
  ⟨3626744,3902040⟩,
  ⟨3626686,3901986⟩,
  ⟨3626629,3901933⟩,
  ⟨3626571,3901879⟩,
  ⟨3626513,3901825⟩,
  ⟨3626455,3901772⟩,
  ⟨3626398,3901718⟩,
  ⟨3626340,3901664⟩,
  ⟨3626282,3901611⟩
]

theorem screenA294200Block08992_09024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08992 screenA294200Boundary09024 screenA294200Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 8992 screenA294200Rows08992_09024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09024_09056 : List CellEndpoint := [
  ⟨3626224,3901557⟩,
  ⟨3626167,3901503⟩,
  ⟨3626109,3901450⟩,
  ⟨3626051,3901396⟩,
  ⟨3625994,3901342⟩,
  ⟨3625936,3901289⟩,
  ⟨3625878,3901235⟩,
  ⟨3625821,3901182⟩,
  ⟨3625763,3901128⟩,
  ⟨3625705,3901074⟩,
  ⟨3625648,3901021⟩,
  ⟨3625590,3900967⟩,
  ⟨3625532,3900914⟩,
  ⟨3625475,3900860⟩,
  ⟨3625417,3900807⟩,
  ⟨3625359,3900753⟩,
  ⟨3625302,3900699⟩,
  ⟨3625244,3900646⟩,
  ⟨3625186,3900592⟩,
  ⟨3625129,3900539⟩,
  ⟨3625071,3900485⟩,
  ⟨3625013,3900432⟩,
  ⟨3624956,3900378⟩,
  ⟨3624898,3900325⟩,
  ⟨3624841,3900271⟩,
  ⟨3624783,3900218⟩,
  ⟨3624725,3900164⟩,
  ⟨3624668,3900111⟩,
  ⟨3624610,3900057⟩,
  ⟨3624553,3900004⟩,
  ⟨3624495,3899950⟩,
  ⟨3624438,3899897⟩
]

theorem screenA294200Block09024_09056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09024 screenA294200Boundary09056 screenA294200Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9024 screenA294200Rows09024_09056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09056_09088 : List CellEndpoint := [
  ⟨3624380,3899843⟩,
  ⟨3624322,3899790⟩,
  ⟨3624265,3899736⟩,
  ⟨3624207,3899683⟩,
  ⟨3624150,3899629⟩,
  ⟨3624092,3899576⟩,
  ⟨3624035,3899522⟩,
  ⟨3623977,3899469⟩,
  ⟨3623920,3899416⟩,
  ⟨3623862,3899362⟩,
  ⟨3623805,3899309⟩,
  ⟨3623747,3899255⟩,
  ⟨3623690,3899202⟩,
  ⟨3623632,3899149⟩,
  ⟨3623575,3899095⟩,
  ⟨3623517,3899042⟩,
  ⟨3623460,3898988⟩,
  ⟨3623402,3898935⟩,
  ⟨3623345,3898882⟩,
  ⟨3623287,3898828⟩,
  ⟨3623230,3898775⟩,
  ⟨3623172,3898721⟩,
  ⟨3623115,3898668⟩,
  ⟨3623058,3898615⟩,
  ⟨3623000,3898561⟩,
  ⟨3622943,3898508⟩,
  ⟨3622885,3898455⟩,
  ⟨3622828,3898401⟩,
  ⟨3622770,3898348⟩,
  ⟨3622713,3898295⟩,
  ⟨3622656,3898241⟩,
  ⟨3622598,3898188⟩
]

theorem screenA294200Block09056_09088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09056 screenA294200Boundary09088 screenA294200Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9056 screenA294200Rows09056_09088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09088_09120 : List CellEndpoint := [
  ⟨3622541,3898135⟩,
  ⟨3622483,3898081⟩,
  ⟨3622426,3898028⟩,
  ⟨3622369,3897975⟩,
  ⟨3622311,3897922⟩,
  ⟨3622254,3897868⟩,
  ⟨3622197,3897815⟩,
  ⟨3622139,3897762⟩,
  ⟨3622082,3897709⟩,
  ⟨3622025,3897655⟩,
  ⟨3621967,3897602⟩,
  ⟨3621910,3897549⟩,
  ⟨3621853,3897496⟩,
  ⟨3621795,3897442⟩,
  ⟨3621738,3897389⟩,
  ⟨3621681,3897336⟩,
  ⟨3621623,3897283⟩,
  ⟨3621566,3897229⟩,
  ⟨3621509,3897176⟩,
  ⟨3621451,3897123⟩,
  ⟨3621394,3897070⟩,
  ⟨3621337,3897017⟩,
  ⟨3621280,3896963⟩,
  ⟨3621222,3896910⟩,
  ⟨3621165,3896857⟩,
  ⟨3621108,3896804⟩,
  ⟨3621050,3896751⟩,
  ⟨3620993,3896697⟩,
  ⟨3620936,3896644⟩,
  ⟨3620879,3896591⟩,
  ⟨3620821,3896538⟩,
  ⟨3620764,3896485⟩
]

theorem screenA294200Block09088_09120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09088 screenA294200Boundary09120 screenA294200Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9088 screenA294200Rows09088_09120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09120_09152 : List CellEndpoint := [
  ⟨3620707,3896432⟩,
  ⟨3620650,3896379⟩,
  ⟨3620593,3896325⟩,
  ⟨3620535,3896272⟩,
  ⟨3620478,3896219⟩,
  ⟨3620421,3896166⟩,
  ⟨3620364,3896113⟩,
  ⟨3620307,3896060⟩,
  ⟨3620249,3896007⟩,
  ⟨3620192,3895954⟩,
  ⟨3620135,3895901⟩,
  ⟨3620078,3895848⟩,
  ⟨3620021,3895794⟩,
  ⟨3619964,3895741⟩,
  ⟨3619906,3895688⟩,
  ⟨3619849,3895635⟩,
  ⟨3619792,3895582⟩,
  ⟨3619735,3895529⟩,
  ⟨3619678,3895476⟩,
  ⟨3619621,3895423⟩,
  ⟨3619564,3895370⟩,
  ⟨3619507,3895317⟩,
  ⟨3619449,3895264⟩,
  ⟨3619392,3895211⟩,
  ⟨3619335,3895158⟩,
  ⟨3619278,3895105⟩,
  ⟨3619221,3895052⟩,
  ⟨3619164,3894999⟩,
  ⟨3619107,3894946⟩,
  ⟨3619050,3894893⟩,
  ⟨3618993,3894840⟩,
  ⟨3618936,3894787⟩
]

theorem screenA294200Block09120_09152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09120 screenA294200Boundary09152 screenA294200Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9120 screenA294200Rows09120_09152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09152_09184 : List CellEndpoint := [
  ⟨3618879,3894734⟩,
  ⟨3618822,3894681⟩,
  ⟨3618765,3894628⟩,
  ⟨3618708,3894575⟩,
  ⟨3618650,3894522⟩,
  ⟨3618593,3894469⟩,
  ⟨3618536,3894416⟩,
  ⟨3618479,3894363⟩,
  ⟨3618422,3894310⟩,
  ⟨3618365,3894257⟩,
  ⟨3618308,3894204⟩,
  ⟨3618251,3894152⟩,
  ⟨3618194,3894099⟩,
  ⟨3618137,3894046⟩,
  ⟨3618080,3893993⟩,
  ⟨3618023,3893940⟩,
  ⟨3617966,3893887⟩,
  ⟨3617909,3893834⟩,
  ⟨3617853,3893781⟩,
  ⟨3617796,3893728⟩,
  ⟨3617739,3893676⟩,
  ⟨3617682,3893623⟩,
  ⟨3617625,3893570⟩,
  ⟨3617568,3893517⟩,
  ⟨3617511,3893464⟩,
  ⟨3617454,3893411⟩,
  ⟨3617397,3893358⟩,
  ⟨3617340,3893306⟩,
  ⟨3617283,3893253⟩,
  ⟨3617226,3893200⟩,
  ⟨3617169,3893147⟩,
  ⟨3617112,3893094⟩
]

theorem screenA294200Block09152_09184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09152 screenA294200Boundary09184 screenA294200Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9152 screenA294200Rows09152_09184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows09184_09216 : List CellEndpoint := [
  ⟨3617056,3893041⟩,
  ⟨3616999,3892989⟩,
  ⟨3616942,3892936⟩,
  ⟨3616885,3892883⟩,
  ⟨3616828,3892830⟩,
  ⟨3616771,3892777⟩,
  ⟨3616714,3892725⟩,
  ⟨3616657,3892672⟩,
  ⟨3616601,3892619⟩,
  ⟨3616544,3892566⟩,
  ⟨3616487,3892514⟩,
  ⟨3616430,3892461⟩,
  ⟨3616373,3892408⟩,
  ⟨3616316,3892355⟩,
  ⟨3616260,3892303⟩,
  ⟨3616203,3892250⟩,
  ⟨3616146,3892197⟩,
  ⟨3616089,3892144⟩,
  ⟨3616032,3892092⟩,
  ⟨3615976,3892039⟩,
  ⟨3615919,3891986⟩,
  ⟨3615862,3891934⟩,
  ⟨3615805,3891881⟩,
  ⟨3615748,3891828⟩,
  ⟨3615692,3891776⟩,
  ⟨3615635,3891723⟩,
  ⟨3615578,3891670⟩,
  ⟨3615521,3891617⟩,
  ⟨3615465,3891565⟩,
  ⟨3615408,3891512⟩,
  ⟨3615351,3891459⟩,
  ⟨3615294,3891407⟩
]

theorem screenA294200Block09184_09216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09184 screenA294200Boundary09216 screenA294200Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 9184 screenA294200Rows09184_09216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows08704_08768 : List CellEndpoint := screenA294200Rows08704_08736++screenA294200Rows08736_08768
theorem screenA294200Block08704_08768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08704 screenA294200Boundary08768 screenA294200Rows08704_08768 :=
  screenA294200Block08704_08736.append screenA294200Block08736_08768

def screenA294200Rows08768_08832 : List CellEndpoint := screenA294200Rows08768_08800++screenA294200Rows08800_08832
theorem screenA294200Block08768_08832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08768 screenA294200Boundary08832 screenA294200Rows08768_08832 :=
  screenA294200Block08768_08800.append screenA294200Block08800_08832

def screenA294200Rows08704_08832 : List CellEndpoint := screenA294200Rows08704_08768++screenA294200Rows08768_08832
theorem screenA294200Block08704_08832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08704 screenA294200Boundary08832 screenA294200Rows08704_08832 :=
  screenA294200Block08704_08768.append screenA294200Block08768_08832

def screenA294200Rows08832_08896 : List CellEndpoint := screenA294200Rows08832_08864++screenA294200Rows08864_08896
theorem screenA294200Block08832_08896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08832 screenA294200Boundary08896 screenA294200Rows08832_08896 :=
  screenA294200Block08832_08864.append screenA294200Block08864_08896

def screenA294200Rows08896_08960 : List CellEndpoint := screenA294200Rows08896_08928++screenA294200Rows08928_08960
theorem screenA294200Block08896_08960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08896 screenA294200Boundary08960 screenA294200Rows08896_08960 :=
  screenA294200Block08896_08928.append screenA294200Block08928_08960

def screenA294200Rows08832_08960 : List CellEndpoint := screenA294200Rows08832_08896++screenA294200Rows08896_08960
theorem screenA294200Block08832_08960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08832 screenA294200Boundary08960 screenA294200Rows08832_08960 :=
  screenA294200Block08832_08896.append screenA294200Block08896_08960

def screenA294200Rows08704_08960 : List CellEndpoint := screenA294200Rows08704_08832++screenA294200Rows08832_08960
theorem screenA294200Block08704_08960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08704 screenA294200Boundary08960 screenA294200Rows08704_08960 :=
  screenA294200Block08704_08832.append screenA294200Block08832_08960

def screenA294200Rows08960_09024 : List CellEndpoint := screenA294200Rows08960_08992++screenA294200Rows08992_09024
theorem screenA294200Block08960_09024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08960 screenA294200Boundary09024 screenA294200Rows08960_09024 :=
  screenA294200Block08960_08992.append screenA294200Block08992_09024

def screenA294200Rows09024_09088 : List CellEndpoint := screenA294200Rows09024_09056++screenA294200Rows09056_09088
theorem screenA294200Block09024_09088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09024 screenA294200Boundary09088 screenA294200Rows09024_09088 :=
  screenA294200Block09024_09056.append screenA294200Block09056_09088

def screenA294200Rows08960_09088 : List CellEndpoint := screenA294200Rows08960_09024++screenA294200Rows09024_09088
theorem screenA294200Block08960_09088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08960 screenA294200Boundary09088 screenA294200Rows08960_09088 :=
  screenA294200Block08960_09024.append screenA294200Block09024_09088

def screenA294200Rows09088_09152 : List CellEndpoint := screenA294200Rows09088_09120++screenA294200Rows09120_09152
theorem screenA294200Block09088_09152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09088 screenA294200Boundary09152 screenA294200Rows09088_09152 :=
  screenA294200Block09088_09120.append screenA294200Block09120_09152

def screenA294200Rows09152_09216 : List CellEndpoint := screenA294200Rows09152_09184++screenA294200Rows09184_09216
theorem screenA294200Block09152_09216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09152 screenA294200Boundary09216 screenA294200Rows09152_09216 :=
  screenA294200Block09152_09184.append screenA294200Block09184_09216

def screenA294200Rows09088_09216 : List CellEndpoint := screenA294200Rows09088_09152++screenA294200Rows09152_09216
theorem screenA294200Block09088_09216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary09088 screenA294200Boundary09216 screenA294200Rows09088_09216 :=
  screenA294200Block09088_09152.append screenA294200Block09152_09216

def screenA294200Rows08960_09216 : List CellEndpoint := screenA294200Rows08960_09088++screenA294200Rows09088_09216
theorem screenA294200Block08960_09216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08960 screenA294200Boundary09216 screenA294200Rows08960_09216 :=
  screenA294200Block08960_09088.append screenA294200Block09088_09216

def screenA294200Rows08704_09216 : List CellEndpoint := screenA294200Rows08704_08960++screenA294200Rows08960_09216
theorem screenA294200Block08704_09216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary08704 screenA294200Boundary09216 screenA294200Rows08704_09216 :=
  screenA294200Block08704_08960.append screenA294200Block08960_09216

end V8.RealModel.ScreenGrid
