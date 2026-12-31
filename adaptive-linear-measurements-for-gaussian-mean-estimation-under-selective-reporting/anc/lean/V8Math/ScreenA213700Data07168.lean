import V8Math.ScreenA213700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA213700Rows07168_07200 : List CellEndpoint := [
  ⟨3659640,3932519⟩,
  ⟨3659568,3932452⟩,
  ⟨3659496,3932385⟩,
  ⟨3659425,3932318⟩,
  ⟨3659353,3932251⟩,
  ⟨3659281,3932184⟩,
  ⟨3659210,3932117⟩,
  ⟨3659138,3932050⟩,
  ⟨3659066,3931983⟩,
  ⟨3658994,3931916⟩,
  ⟨3658923,3931849⟩,
  ⟨3658851,3931782⟩,
  ⟨3658779,3931715⟩,
  ⟨3658708,3931648⟩,
  ⟨3658636,3931582⟩,
  ⟨3658564,3931515⟩,
  ⟨3658493,3931448⟩,
  ⟨3658421,3931381⟩,
  ⟨3658349,3931314⟩,
  ⟨3658278,3931247⟩,
  ⟨3658206,3931180⟩,
  ⟨3658135,3931113⟩,
  ⟨3658063,3931046⟩,
  ⟨3657991,3930979⟩,
  ⟨3657920,3930913⟩,
  ⟨3657848,3930846⟩,
  ⟨3657777,3930779⟩,
  ⟨3657705,3930712⟩,
  ⟨3657634,3930645⟩,
  ⟨3657562,3930578⟩,
  ⟨3657491,3930512⟩,
  ⟨3657419,3930445⟩
]

theorem screenA213700Block07168_07200 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07168 screenA213700Boundary07200 screenA213700Rows07168_07200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7168 screenA213700Rows07168_07200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07200_07232 : List CellEndpoint := [
  ⟨3657348,3930378⟩,
  ⟨3657276,3930311⟩,
  ⟨3657205,3930244⟩,
  ⟨3657133,3930178⟩,
  ⟨3657062,3930111⟩,
  ⟨3656990,3930044⟩,
  ⟨3656919,3929977⟩,
  ⟨3656847,3929911⟩,
  ⟨3656776,3929844⟩,
  ⟨3656704,3929777⟩,
  ⟨3656633,3929711⟩,
  ⟨3656562,3929644⟩,
  ⟨3656490,3929577⟩,
  ⟨3656419,3929511⟩,
  ⟨3656347,3929444⟩,
  ⟨3656276,3929377⟩,
  ⟨3656205,3929311⟩,
  ⟨3656133,3929244⟩,
  ⟨3656062,3929177⟩,
  ⟨3655991,3929111⟩,
  ⟨3655919,3929044⟩,
  ⟨3655848,3928977⟩,
  ⟨3655777,3928911⟩,
  ⟨3655705,3928844⟩,
  ⟨3655634,3928778⟩,
  ⟨3655563,3928711⟩,
  ⟨3655491,3928644⟩,
  ⟨3655420,3928578⟩,
  ⟨3655349,3928511⟩,
  ⟨3655278,3928445⟩,
  ⟨3655206,3928378⟩,
  ⟨3655135,3928312⟩
]

theorem screenA213700Block07200_07232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07200 screenA213700Boundary07232 screenA213700Rows07200_07232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7200 screenA213700Rows07200_07232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07232_07264 : List CellEndpoint := [
  ⟨3655064,3928245⟩,
  ⟨3654993,3928179⟩,
  ⟨3654921,3928112⟩,
  ⟨3654850,3928046⟩,
  ⟨3654779,3927979⟩,
  ⟨3654708,3927913⟩,
  ⟨3654637,3927846⟩,
  ⟨3654565,3927780⟩,
  ⟨3654494,3927713⟩,
  ⟨3654423,3927647⟩,
  ⟨3654352,3927580⟩,
  ⟨3654281,3927514⟩,
  ⟨3654210,3927447⟩,
  ⟨3654139,3927381⟩,
  ⟨3654067,3927315⟩,
  ⟨3653996,3927248⟩,
  ⟨3653925,3927182⟩,
  ⟨3653854,3927115⟩,
  ⟨3653783,3927049⟩,
  ⟨3653712,3926983⟩,
  ⟨3653641,3926916⟩,
  ⟨3653570,3926850⟩,
  ⟨3653499,3926784⟩,
  ⟨3653428,3926717⟩,
  ⟨3653357,3926651⟩,
  ⟨3653286,3926585⟩,
  ⟨3653215,3926518⟩,
  ⟨3653144,3926452⟩,
  ⟨3653073,3926386⟩,
  ⟨3653002,3926319⟩,
  ⟨3652931,3926253⟩,
  ⟨3652860,3926187⟩
]

theorem screenA213700Block07232_07264 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07232 screenA213700Boundary07264 screenA213700Rows07232_07264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7232 screenA213700Rows07232_07264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07264_07296 : List CellEndpoint := [
  ⟨3652789,3926121⟩,
  ⟨3652718,3926054⟩,
  ⟨3652647,3925988⟩,
  ⟨3652576,3925922⟩,
  ⟨3652505,3925856⟩,
  ⟨3652434,3925789⟩,
  ⟨3652363,3925723⟩,
  ⟨3652292,3925657⟩,
  ⟨3652221,3925591⟩,
  ⟨3652150,3925525⟩,
  ⟨3652079,3925458⟩,
  ⟨3652009,3925392⟩,
  ⟨3651938,3925326⟩,
  ⟨3651867,3925260⟩,
  ⟨3651796,3925194⟩,
  ⟨3651725,3925128⟩,
  ⟨3651654,3925061⟩,
  ⟨3651584,3924995⟩,
  ⟨3651513,3924929⟩,
  ⟨3651442,3924863⟩,
  ⟨3651371,3924797⟩,
  ⟨3651300,3924731⟩,
  ⟨3651229,3924665⟩,
  ⟨3651159,3924599⟩,
  ⟨3651088,3924533⟩,
  ⟨3651017,3924467⟩,
  ⟨3650946,3924401⟩,
  ⟨3650876,3924335⟩,
  ⟨3650805,3924268⟩,
  ⟨3650734,3924202⟩,
  ⟨3650663,3924136⟩,
  ⟨3650593,3924070⟩
]

theorem screenA213700Block07264_07296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07264 screenA213700Boundary07296 screenA213700Rows07264_07296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7264 screenA213700Rows07264_07296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07296_07328 : List CellEndpoint := [
  ⟨3650522,3924004⟩,
  ⟨3650451,3923938⟩,
  ⟨3650381,3923872⟩,
  ⟨3650310,3923806⟩,
  ⟨3650239,3923740⟩,
  ⟨3650169,3923674⟩,
  ⟨3650098,3923609⟩,
  ⟨3650027,3923543⟩,
  ⟨3649957,3923477⟩,
  ⟨3649886,3923411⟩,
  ⟨3649815,3923345⟩,
  ⟨3649745,3923279⟩,
  ⟨3649674,3923213⟩,
  ⟨3649604,3923147⟩,
  ⟨3649533,3923081⟩,
  ⟨3649462,3923015⟩,
  ⟨3649392,3922949⟩,
  ⟨3649321,3922884⟩,
  ⟨3649251,3922818⟩,
  ⟨3649180,3922752⟩,
  ⟨3649110,3922686⟩,
  ⟨3649039,3922620⟩,
  ⟨3648969,3922554⟩,
  ⟨3648898,3922488⟩,
  ⟨3648828,3922423⟩,
  ⟨3648757,3922357⟩,
  ⟨3648687,3922291⟩,
  ⟨3648616,3922225⟩,
  ⟨3648546,3922159⟩,
  ⟨3648475,3922094⟩,
  ⟨3648405,3922028⟩,
  ⟨3648334,3921962⟩
]

theorem screenA213700Block07296_07328 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07296 screenA213700Boundary07328 screenA213700Rows07296_07328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7296 screenA213700Rows07296_07328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07328_07360 : List CellEndpoint := [
  ⟨3648264,3921896⟩,
  ⟨3648193,3921831⟩,
  ⟨3648123,3921765⟩,
  ⟨3648053,3921699⟩,
  ⟨3647982,3921633⟩,
  ⟨3647912,3921568⟩,
  ⟨3647841,3921502⟩,
  ⟨3647771,3921436⟩,
  ⟨3647701,3921371⟩,
  ⟨3647630,3921305⟩,
  ⟨3647560,3921239⟩,
  ⟨3647489,3921174⟩,
  ⟨3647419,3921108⟩,
  ⟨3647349,3921042⟩,
  ⟨3647278,3920977⟩,
  ⟨3647208,3920911⟩,
  ⟨3647138,3920845⟩,
  ⟨3647068,3920780⟩,
  ⟨3646997,3920714⟩,
  ⟨3646927,3920649⟩,
  ⟨3646857,3920583⟩,
  ⟨3646786,3920518⟩,
  ⟨3646716,3920452⟩,
  ⟨3646646,3920386⟩,
  ⟨3646576,3920321⟩,
  ⟨3646505,3920255⟩,
  ⟨3646435,3920190⟩,
  ⟨3646365,3920124⟩,
  ⟨3646295,3920059⟩,
  ⟨3646225,3919993⟩,
  ⟨3646154,3919928⟩,
  ⟨3646084,3919862⟩
]

theorem screenA213700Block07328_07360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07328 screenA213700Boundary07360 screenA213700Rows07328_07360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7328 screenA213700Rows07328_07360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07360_07392 : List CellEndpoint := [
  ⟨3646014,3919797⟩,
  ⟨3645944,3919731⟩,
  ⟨3645874,3919666⟩,
  ⟨3645804,3919600⟩,
  ⟨3645733,3919535⟩,
  ⟨3645663,3919469⟩,
  ⟨3645593,3919404⟩,
  ⟨3645523,3919338⟩,
  ⟨3645453,3919273⟩,
  ⟨3645383,3919208⟩,
  ⟨3645313,3919142⟩,
  ⟨3645243,3919077⟩,
  ⟨3645172,3919011⟩,
  ⟨3645102,3918946⟩,
  ⟨3645032,3918881⟩,
  ⟨3644962,3918815⟩,
  ⟨3644892,3918750⟩,
  ⟨3644822,3918684⟩,
  ⟨3644752,3918619⟩,
  ⟨3644682,3918554⟩,
  ⟨3644612,3918488⟩,
  ⟨3644542,3918423⟩,
  ⟨3644472,3918358⟩,
  ⟨3644402,3918292⟩,
  ⟨3644332,3918227⟩,
  ⟨3644262,3918162⟩,
  ⟨3644192,3918096⟩,
  ⟨3644122,3918031⟩,
  ⟨3644052,3917966⟩,
  ⟨3643982,3917901⟩,
  ⟨3643912,3917835⟩,
  ⟨3643842,3917770⟩
]

theorem screenA213700Block07360_07392 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07360 screenA213700Boundary07392 screenA213700Rows07360_07392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7360 screenA213700Rows07360_07392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07392_07424 : List CellEndpoint := [
  ⟨3643773,3917705⟩,
  ⟨3643703,3917640⟩,
  ⟨3643633,3917574⟩,
  ⟨3643563,3917509⟩,
  ⟨3643493,3917444⟩,
  ⟨3643423,3917379⟩,
  ⟨3643353,3917314⟩,
  ⟨3643283,3917248⟩,
  ⟨3643213,3917183⟩,
  ⟨3643144,3917118⟩,
  ⟨3643074,3917053⟩,
  ⟨3643004,3916988⟩,
  ⟨3642934,3916923⟩,
  ⟨3642864,3916857⟩,
  ⟨3642794,3916792⟩,
  ⟨3642725,3916727⟩,
  ⟨3642655,3916662⟩,
  ⟨3642585,3916597⟩,
  ⟨3642515,3916532⟩,
  ⟨3642446,3916467⟩,
  ⟨3642376,3916402⟩,
  ⟨3642306,3916337⟩,
  ⟨3642236,3916272⟩,
  ⟨3642167,3916206⟩,
  ⟨3642097,3916141⟩,
  ⟨3642027,3916076⟩,
  ⟨3641957,3916011⟩,
  ⟨3641888,3915946⟩,
  ⟨3641818,3915881⟩,
  ⟨3641748,3915816⟩,
  ⟨3641679,3915751⟩,
  ⟨3641609,3915686⟩
]

theorem screenA213700Block07392_07424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07392 screenA213700Boundary07424 screenA213700Rows07392_07424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7392 screenA213700Rows07392_07424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07424_07456 : List CellEndpoint := [
  ⟨3641539,3915621⟩,
  ⟨3641470,3915556⟩,
  ⟨3641400,3915491⟩,
  ⟨3641330,3915426⟩,
  ⟨3641261,3915361⟩,
  ⟨3641191,3915296⟩,
  ⟨3641121,3915231⟩,
  ⟨3641052,3915167⟩,
  ⟨3640982,3915102⟩,
  ⟨3640913,3915037⟩,
  ⟨3640843,3914972⟩,
  ⟨3640773,3914907⟩,
  ⟨3640704,3914842⟩,
  ⟨3640634,3914777⟩,
  ⟨3640565,3914712⟩,
  ⟨3640495,3914647⟩,
  ⟨3640426,3914582⟩,
  ⟨3640356,3914518⟩,
  ⟨3640287,3914453⟩,
  ⟨3640217,3914388⟩,
  ⟨3640148,3914323⟩,
  ⟨3640078,3914258⟩,
  ⟨3640009,3914193⟩,
  ⟨3639939,3914129⟩,
  ⟨3639870,3914064⟩,
  ⟨3639800,3913999⟩,
  ⟨3639731,3913934⟩,
  ⟨3639661,3913869⟩,
  ⟨3639592,3913805⟩,
  ⟨3639522,3913740⟩,
  ⟨3639453,3913675⟩,
  ⟨3639383,3913610⟩
]

theorem screenA213700Block07424_07456 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07424 screenA213700Boundary07456 screenA213700Rows07424_07456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7424 screenA213700Rows07424_07456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07456_07488 : List CellEndpoint := [
  ⟨3639314,3913546⟩,
  ⟨3639245,3913481⟩,
  ⟨3639175,3913416⟩,
  ⟨3639106,3913351⟩,
  ⟨3639036,3913287⟩,
  ⟨3638967,3913222⟩,
  ⟨3638898,3913157⟩,
  ⟨3638828,3913093⟩,
  ⟨3638759,3913028⟩,
  ⟨3638690,3912963⟩,
  ⟨3638620,3912899⟩,
  ⟨3638551,3912834⟩,
  ⟨3638482,3912769⟩,
  ⟨3638412,3912705⟩,
  ⟨3638343,3912640⟩,
  ⟨3638274,3912575⟩,
  ⟨3638205,3912511⟩,
  ⟨3638135,3912446⟩,
  ⟨3638066,3912381⟩,
  ⟨3637997,3912317⟩,
  ⟨3637927,3912252⟩,
  ⟨3637858,3912188⟩,
  ⟨3637789,3912123⟩,
  ⟨3637720,3912059⟩,
  ⟨3637650,3911994⟩,
  ⟨3637581,3911929⟩,
  ⟨3637512,3911865⟩,
  ⟨3637443,3911800⟩,
  ⟨3637374,3911736⟩,
  ⟨3637304,3911671⟩,
  ⟨3637235,3911607⟩,
  ⟨3637166,3911542⟩
]

theorem screenA213700Block07456_07488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07456 screenA213700Boundary07488 screenA213700Rows07456_07488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7456 screenA213700Rows07456_07488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07488_07520 : List CellEndpoint := [
  ⟨3637097,3911478⟩,
  ⟨3637028,3911413⟩,
  ⟨3636959,3911349⟩,
  ⟨3636890,3911284⟩,
  ⟨3636820,3911220⟩,
  ⟨3636751,3911155⟩,
  ⟨3636682,3911091⟩,
  ⟨3636613,3911026⟩,
  ⟨3636544,3910962⟩,
  ⟨3636475,3910898⟩,
  ⟨3636406,3910833⟩,
  ⟨3636337,3910769⟩,
  ⟨3636268,3910704⟩,
  ⟨3636199,3910640⟩,
  ⟨3636130,3910576⟩,
  ⟨3636061,3910511⟩,
  ⟨3635991,3910447⟩,
  ⟨3635922,3910382⟩,
  ⟨3635853,3910318⟩,
  ⟨3635784,3910254⟩,
  ⟨3635715,3910189⟩,
  ⟨3635646,3910125⟩,
  ⟨3635577,3910061⟩,
  ⟨3635508,3909996⟩,
  ⟨3635440,3909932⟩,
  ⟨3635371,3909868⟩,
  ⟨3635302,3909803⟩,
  ⟨3635233,3909739⟩,
  ⟨3635164,3909675⟩,
  ⟨3635095,3909611⟩,
  ⟨3635026,3909546⟩,
  ⟨3634957,3909482⟩
]

theorem screenA213700Block07488_07520 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07488 screenA213700Boundary07520 screenA213700Rows07488_07520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7488 screenA213700Rows07488_07520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07520_07552 : List CellEndpoint := [
  ⟨3634888,3909418⟩,
  ⟨3634819,3909354⟩,
  ⟨3634750,3909289⟩,
  ⟨3634681,3909225⟩,
  ⟨3634612,3909161⟩,
  ⟨3634544,3909097⟩,
  ⟨3634475,3909032⟩,
  ⟨3634406,3908968⟩,
  ⟨3634337,3908904⟩,
  ⟨3634268,3908840⟩,
  ⟨3634199,3908776⟩,
  ⟨3634131,3908712⟩,
  ⟨3634062,3908647⟩,
  ⟨3633993,3908583⟩,
  ⟨3633924,3908519⟩,
  ⟨3633855,3908455⟩,
  ⟨3633786,3908391⟩,
  ⟨3633718,3908327⟩,
  ⟨3633649,3908263⟩,
  ⟨3633580,3908198⟩,
  ⟨3633511,3908134⟩,
  ⟨3633443,3908070⟩,
  ⟨3633374,3908006⟩,
  ⟨3633305,3907942⟩,
  ⟨3633236,3907878⟩,
  ⟨3633168,3907814⟩,
  ⟨3633099,3907750⟩,
  ⟨3633030,3907686⟩,
  ⟨3632962,3907622⟩,
  ⟨3632893,3907558⟩,
  ⟨3632824,3907494⟩,
  ⟨3632756,3907430⟩
]

theorem screenA213700Block07520_07552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07520 screenA213700Boundary07552 screenA213700Rows07520_07552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7520 screenA213700Rows07520_07552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07552_07584 : List CellEndpoint := [
  ⟨3632687,3907366⟩,
  ⟨3632618,3907302⟩,
  ⟨3632550,3907238⟩,
  ⟨3632481,3907174⟩,
  ⟨3632412,3907110⟩,
  ⟨3632344,3907046⟩,
  ⟨3632275,3906982⟩,
  ⟨3632206,3906918⟩,
  ⟨3632138,3906854⟩,
  ⟨3632069,3906790⟩,
  ⟨3632001,3906726⟩,
  ⟨3631932,3906662⟩,
  ⟨3631863,3906598⟩,
  ⟨3631795,3906534⟩,
  ⟨3631726,3906470⟩,
  ⟨3631658,3906406⟩,
  ⟨3631589,3906342⟩,
  ⟨3631521,3906279⟩,
  ⟨3631452,3906215⟩,
  ⟨3631384,3906151⟩,
  ⟨3631315,3906087⟩,
  ⟨3631247,3906023⟩,
  ⟨3631178,3905959⟩,
  ⟨3631110,3905895⟩,
  ⟨3631041,3905832⟩,
  ⟨3630973,3905768⟩,
  ⟨3630904,3905704⟩,
  ⟨3630836,3905640⟩,
  ⟨3630767,3905576⟩,
  ⟨3630699,3905513⟩,
  ⟨3630631,3905449⟩,
  ⟨3630562,3905385⟩
]

theorem screenA213700Block07552_07584 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07552 screenA213700Boundary07584 screenA213700Rows07552_07584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7552 screenA213700Rows07552_07584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07584_07616 : List CellEndpoint := [
  ⟨3630494,3905321⟩,
  ⟨3630425,3905257⟩,
  ⟨3630357,3905194⟩,
  ⟨3630288,3905130⟩,
  ⟨3630220,3905066⟩,
  ⟨3630152,3905002⟩,
  ⟨3630083,3904939⟩,
  ⟨3630015,3904875⟩,
  ⟨3629947,3904811⟩,
  ⟨3629878,3904748⟩,
  ⟨3629810,3904684⟩,
  ⟨3629742,3904620⟩,
  ⟨3629673,3904557⟩,
  ⟨3629605,3904493⟩,
  ⟨3629537,3904429⟩,
  ⟨3629468,3904366⟩,
  ⟨3629400,3904302⟩,
  ⟨3629332,3904238⟩,
  ⟨3629263,3904175⟩,
  ⟨3629195,3904111⟩,
  ⟨3629127,3904047⟩,
  ⟨3629059,3903984⟩,
  ⟨3628990,3903920⟩,
  ⟨3628922,3903856⟩,
  ⟨3628854,3903793⟩,
  ⟨3628786,3903729⟩,
  ⟨3628717,3903666⟩,
  ⟨3628649,3903602⟩,
  ⟨3628581,3903539⟩,
  ⟨3628513,3903475⟩,
  ⟨3628445,3903411⟩,
  ⟨3628376,3903348⟩
]

theorem screenA213700Block07584_07616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07584 screenA213700Boundary07616 screenA213700Rows07584_07616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7584 screenA213700Rows07584_07616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07616_07648 : List CellEndpoint := [
  ⟨3628308,3903284⟩,
  ⟨3628240,3903221⟩,
  ⟨3628172,3903157⟩,
  ⟨3628104,3903094⟩,
  ⟨3628036,3903030⟩,
  ⟨3627967,3902967⟩,
  ⟨3627899,3902903⟩,
  ⟨3627831,3902840⟩,
  ⟨3627763,3902776⟩,
  ⟨3627695,3902713⟩,
  ⟨3627627,3902649⟩,
  ⟨3627559,3902586⟩,
  ⟨3627491,3902523⟩,
  ⟨3627423,3902459⟩,
  ⟨3627355,3902396⟩,
  ⟨3627287,3902332⟩,
  ⟨3627218,3902269⟩,
  ⟨3627150,3902205⟩,
  ⟨3627082,3902142⟩,
  ⟨3627014,3902079⟩,
  ⟨3626946,3902015⟩,
  ⟨3626878,3901952⟩,
  ⟨3626810,3901889⟩,
  ⟨3626742,3901825⟩,
  ⟨3626674,3901762⟩,
  ⟨3626606,3901698⟩,
  ⟨3626538,3901635⟩,
  ⟨3626470,3901572⟩,
  ⟨3626402,3901508⟩,
  ⟨3626334,3901445⟩,
  ⟨3626266,3901382⟩,
  ⟨3626199,3901319⟩
]

theorem screenA213700Block07616_07648 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07616 screenA213700Boundary07648 screenA213700Rows07616_07648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7616 screenA213700Rows07616_07648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07648_07680 : List CellEndpoint := [
  ⟨3626131,3901255⟩,
  ⟨3626063,3901192⟩,
  ⟨3625995,3901129⟩,
  ⟨3625927,3901065⟩,
  ⟨3625859,3901002⟩,
  ⟨3625791,3900939⟩,
  ⟨3625723,3900876⟩,
  ⟨3625655,3900812⟩,
  ⟨3625587,3900749⟩,
  ⟨3625520,3900686⟩,
  ⟨3625452,3900623⟩,
  ⟨3625384,3900559⟩,
  ⟨3625316,3900496⟩,
  ⟨3625248,3900433⟩,
  ⟨3625180,3900370⟩,
  ⟨3625112,3900307⟩,
  ⟨3625045,3900243⟩,
  ⟨3624977,3900180⟩,
  ⟨3624909,3900117⟩,
  ⟨3624841,3900054⟩,
  ⟨3624773,3899991⟩,
  ⟨3624706,3899928⟩,
  ⟨3624638,3899864⟩,
  ⟨3624570,3899801⟩,
  ⟨3624502,3899738⟩,
  ⟨3624435,3899675⟩,
  ⟨3624367,3899612⟩,
  ⟨3624299,3899549⟩,
  ⟨3624231,3899486⟩,
  ⟨3624164,3899423⟩,
  ⟨3624096,3899360⟩,
  ⟨3624028,3899297⟩
]

theorem screenA213700Block07648_07680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07648 screenA213700Boundary07680 screenA213700Rows07648_07680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 165000 125 115 1950000 7648 screenA213700Rows07648_07680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA213700Rows07168_07232 : List CellEndpoint := screenA213700Rows07168_07200++screenA213700Rows07200_07232
theorem screenA213700Block07168_07232 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07168 screenA213700Boundary07232 screenA213700Rows07168_07232 :=
  screenA213700Block07168_07200.append screenA213700Block07200_07232

def screenA213700Rows07232_07296 : List CellEndpoint := screenA213700Rows07232_07264++screenA213700Rows07264_07296
theorem screenA213700Block07232_07296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07232 screenA213700Boundary07296 screenA213700Rows07232_07296 :=
  screenA213700Block07232_07264.append screenA213700Block07264_07296

def screenA213700Rows07168_07296 : List CellEndpoint := screenA213700Rows07168_07232++screenA213700Rows07232_07296
theorem screenA213700Block07168_07296 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07168 screenA213700Boundary07296 screenA213700Rows07168_07296 :=
  screenA213700Block07168_07232.append screenA213700Block07232_07296

def screenA213700Rows07296_07360 : List CellEndpoint := screenA213700Rows07296_07328++screenA213700Rows07328_07360
theorem screenA213700Block07296_07360 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07296 screenA213700Boundary07360 screenA213700Rows07296_07360 :=
  screenA213700Block07296_07328.append screenA213700Block07328_07360

def screenA213700Rows07360_07424 : List CellEndpoint := screenA213700Rows07360_07392++screenA213700Rows07392_07424
theorem screenA213700Block07360_07424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07360 screenA213700Boundary07424 screenA213700Rows07360_07424 :=
  screenA213700Block07360_07392.append screenA213700Block07392_07424

def screenA213700Rows07296_07424 : List CellEndpoint := screenA213700Rows07296_07360++screenA213700Rows07360_07424
theorem screenA213700Block07296_07424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07296 screenA213700Boundary07424 screenA213700Rows07296_07424 :=
  screenA213700Block07296_07360.append screenA213700Block07360_07424

def screenA213700Rows07168_07424 : List CellEndpoint := screenA213700Rows07168_07296++screenA213700Rows07296_07424
theorem screenA213700Block07168_07424 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07168 screenA213700Boundary07424 screenA213700Rows07168_07424 :=
  screenA213700Block07168_07296.append screenA213700Block07296_07424

def screenA213700Rows07424_07488 : List CellEndpoint := screenA213700Rows07424_07456++screenA213700Rows07456_07488
theorem screenA213700Block07424_07488 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07424 screenA213700Boundary07488 screenA213700Rows07424_07488 :=
  screenA213700Block07424_07456.append screenA213700Block07456_07488

def screenA213700Rows07488_07552 : List CellEndpoint := screenA213700Rows07488_07520++screenA213700Rows07520_07552
theorem screenA213700Block07488_07552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07488 screenA213700Boundary07552 screenA213700Rows07488_07552 :=
  screenA213700Block07488_07520.append screenA213700Block07520_07552

def screenA213700Rows07424_07552 : List CellEndpoint := screenA213700Rows07424_07488++screenA213700Rows07488_07552
theorem screenA213700Block07424_07552 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07424 screenA213700Boundary07552 screenA213700Rows07424_07552 :=
  screenA213700Block07424_07488.append screenA213700Block07488_07552

def screenA213700Rows07552_07616 : List CellEndpoint := screenA213700Rows07552_07584++screenA213700Rows07584_07616
theorem screenA213700Block07552_07616 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07552 screenA213700Boundary07616 screenA213700Rows07552_07616 :=
  screenA213700Block07552_07584.append screenA213700Block07584_07616

def screenA213700Rows07616_07680 : List CellEndpoint := screenA213700Rows07616_07648++screenA213700Rows07648_07680
theorem screenA213700Block07616_07680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07616 screenA213700Boundary07680 screenA213700Rows07616_07680 :=
  screenA213700Block07616_07648.append screenA213700Block07648_07680

def screenA213700Rows07552_07680 : List CellEndpoint := screenA213700Rows07552_07616++screenA213700Rows07616_07680
theorem screenA213700Block07552_07680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07552 screenA213700Boundary07680 screenA213700Rows07552_07680 :=
  screenA213700Block07552_07616.append screenA213700Block07616_07680

def screenA213700Rows07424_07680 : List CellEndpoint := screenA213700Rows07424_07552++screenA213700Rows07552_07680
theorem screenA213700Block07424_07680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07424 screenA213700Boundary07680 screenA213700Rows07424_07680 :=
  screenA213700Block07424_07552.append screenA213700Block07552_07680

def screenA213700Rows07168_07680 : List CellEndpoint := screenA213700Rows07168_07424++screenA213700Rows07424_07680
theorem screenA213700Block07168_07680 : GridCertificateBlock screenA213700Parameters screenA213700Boundary07168 screenA213700Boundary07680 screenA213700Rows07168_07680 :=
  screenA213700Block07168_07424.append screenA213700Block07424_07680

end V8.RealModel.ScreenGrid
