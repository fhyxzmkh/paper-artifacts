import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows10752_10784 : List CellEndpoint := [
  ⟨3422830,3714049⟩,
  ⟨3422778,3714001⟩,
  ⟨3422726,3713954⟩,
  ⟨3422674,3713907⟩,
  ⟨3422623,3713860⟩,
  ⟨3422571,3713813⟩,
  ⟨3422519,3713766⟩,
  ⟨3422467,3713719⟩,
  ⟨3422415,3713672⟩,
  ⟨3422363,3713625⟩,
  ⟨3422312,3713578⟩,
  ⟨3422260,3713531⟩,
  ⟨3422208,3713484⟩,
  ⟨3422156,3713437⟩,
  ⟨3422104,3713390⟩,
  ⟨3422053,3713343⟩,
  ⟨3422001,3713296⟩,
  ⟨3421949,3713249⟩,
  ⟨3421897,3713202⟩,
  ⟨3421845,3713155⟩,
  ⟨3421794,3713108⟩,
  ⟨3421742,3713061⟩,
  ⟨3421690,3713014⟩,
  ⟨3421638,3712967⟩,
  ⟨3421586,3712921⟩,
  ⟨3421535,3712874⟩,
  ⟨3421483,3712827⟩,
  ⟨3421431,3712780⟩,
  ⟨3421379,3712733⟩,
  ⟨3421328,3712686⟩,
  ⟨3421276,3712639⟩,
  ⟨3421224,3712592⟩
]

theorem screenA198400Block10752_10784 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10752 screenA198400Boundary10784 screenA198400Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10752 screenA198400Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10784_10816 : List CellEndpoint := [
  ⟨3421172,3712545⟩,
  ⟨3421121,3712498⟩,
  ⟨3421069,3712451⟩,
  ⟨3421017,3712404⟩,
  ⟨3420966,3712357⟩,
  ⟨3420914,3712310⟩,
  ⟨3420862,3712264⟩,
  ⟨3420810,3712217⟩,
  ⟨3420759,3712170⟩,
  ⟨3420707,3712123⟩,
  ⟨3420655,3712076⟩,
  ⟨3420604,3712029⟩,
  ⟨3420552,3711982⟩,
  ⟨3420500,3711935⟩,
  ⟨3420448,3711888⟩,
  ⟨3420397,3711842⟩,
  ⟨3420345,3711795⟩,
  ⟨3420293,3711748⟩,
  ⟨3420242,3711701⟩,
  ⟨3420190,3711654⟩,
  ⟨3420138,3711607⟩,
  ⟨3420087,3711560⟩,
  ⟨3420035,3711514⟩,
  ⟨3419983,3711467⟩,
  ⟨3419932,3711420⟩,
  ⟨3419880,3711373⟩,
  ⟨3419828,3711326⟩,
  ⟨3419777,3711279⟩,
  ⟨3419725,3711233⟩,
  ⟨3419673,3711186⟩,
  ⟨3419622,3711139⟩,
  ⟨3419570,3711092⟩
]

theorem screenA198400Block10784_10816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10784 screenA198400Boundary10816 screenA198400Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10784 screenA198400Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10816_10848 : List CellEndpoint := [
  ⟨3419519,3711045⟩,
  ⟨3419467,3710999⟩,
  ⟨3419415,3710952⟩,
  ⟨3419364,3710905⟩,
  ⟨3419312,3710858⟩,
  ⟨3419260,3710811⟩,
  ⟨3419209,3710765⟩,
  ⟨3419157,3710718⟩,
  ⟨3419106,3710671⟩,
  ⟨3419054,3710624⟩,
  ⟨3419002,3710578⟩,
  ⟨3418951,3710531⟩,
  ⟨3418899,3710484⟩,
  ⟨3418848,3710437⟩,
  ⟨3418796,3710391⟩,
  ⟨3418745,3710344⟩,
  ⟨3418693,3710297⟩,
  ⟨3418641,3710250⟩,
  ⟨3418590,3710204⟩,
  ⟨3418538,3710157⟩,
  ⟨3418487,3710110⟩,
  ⟨3418435,3710063⟩,
  ⟨3418384,3710017⟩,
  ⟨3418332,3709970⟩,
  ⟨3418281,3709923⟩,
  ⟨3418229,3709877⟩,
  ⟨3418178,3709830⟩,
  ⟨3418126,3709783⟩,
  ⟨3418075,3709736⟩,
  ⟨3418023,3709690⟩,
  ⟨3417972,3709643⟩,
  ⟨3417920,3709596⟩
]

theorem screenA198400Block10816_10848 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10816 screenA198400Boundary10848 screenA198400Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10816 screenA198400Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10848_10880 : List CellEndpoint := [
  ⟨3417869,3709550⟩,
  ⟨3417817,3709503⟩,
  ⟨3417766,3709456⟩,
  ⟨3417714,3709410⟩,
  ⟨3417663,3709363⟩,
  ⟨3417611,3709316⟩,
  ⟨3417560,3709270⟩,
  ⟨3417508,3709223⟩,
  ⟨3417457,3709176⟩,
  ⟨3417405,3709130⟩,
  ⟨3417354,3709083⟩,
  ⟨3417302,3709036⟩,
  ⟨3417251,3708990⟩,
  ⟨3417199,3708943⟩,
  ⟨3417148,3708897⟩,
  ⟨3417096,3708850⟩,
  ⟨3417045,3708803⟩,
  ⟨3416994,3708757⟩,
  ⟨3416942,3708710⟩,
  ⟨3416891,3708663⟩,
  ⟨3416839,3708617⟩,
  ⟨3416788,3708570⟩,
  ⟨3416736,3708524⟩,
  ⟨3416685,3708477⟩,
  ⟨3416634,3708430⟩,
  ⟨3416582,3708384⟩,
  ⟨3416531,3708337⟩,
  ⟨3416479,3708291⟩,
  ⟨3416428,3708244⟩,
  ⟨3416377,3708198⟩,
  ⟨3416325,3708151⟩,
  ⟨3416274,3708104⟩
]

theorem screenA198400Block10848_10880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10848 screenA198400Boundary10880 screenA198400Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10848 screenA198400Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10880_10912 : List CellEndpoint := [
  ⟨3416222,3708058⟩,
  ⟨3416171,3708011⟩,
  ⟨3416120,3707965⟩,
  ⟨3416068,3707918⟩,
  ⟨3416017,3707872⟩,
  ⟨3415966,3707825⟩,
  ⟨3415914,3707779⟩,
  ⟨3415863,3707732⟩,
  ⟨3415811,3707685⟩,
  ⟨3415760,3707639⟩,
  ⟨3415709,3707592⟩,
  ⟨3415657,3707546⟩,
  ⟨3415606,3707499⟩,
  ⟨3415555,3707453⟩,
  ⟨3415503,3707406⟩,
  ⟨3415452,3707360⟩,
  ⟨3415401,3707313⟩,
  ⟨3415349,3707267⟩,
  ⟨3415298,3707220⟩,
  ⟨3415247,3707174⟩,
  ⟨3415195,3707127⟩,
  ⟨3415144,3707081⟩,
  ⟨3415093,3707034⟩,
  ⟨3415042,3706988⟩,
  ⟨3414990,3706941⟩,
  ⟨3414939,3706895⟩,
  ⟨3414888,3706849⟩,
  ⟨3414836,3706802⟩,
  ⟨3414785,3706756⟩,
  ⟨3414734,3706709⟩,
  ⟨3414682,3706663⟩,
  ⟨3414631,3706616⟩
]

theorem screenA198400Block10880_10912 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10880 screenA198400Boundary10912 screenA198400Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10880 screenA198400Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10912_10944 : List CellEndpoint := [
  ⟨3414580,3706570⟩,
  ⟨3414529,3706523⟩,
  ⟨3414477,3706477⟩,
  ⟨3414426,3706431⟩,
  ⟨3414375,3706384⟩,
  ⟨3414324,3706338⟩,
  ⟨3414272,3706291⟩,
  ⟨3414221,3706245⟩,
  ⟨3414170,3706198⟩,
  ⟨3414119,3706152⟩,
  ⟨3414067,3706106⟩,
  ⟨3414016,3706059⟩,
  ⟨3413965,3706013⟩,
  ⟨3413914,3705966⟩,
  ⟨3413862,3705920⟩,
  ⟨3413811,3705874⟩,
  ⟨3413760,3705827⟩,
  ⟨3413709,3705781⟩,
  ⟨3413658,3705735⟩,
  ⟨3413606,3705688⟩,
  ⟨3413555,3705642⟩,
  ⟨3413504,3705595⟩,
  ⟨3413453,3705549⟩,
  ⟨3413402,3705503⟩,
  ⟨3413350,3705456⟩,
  ⟨3413299,3705410⟩,
  ⟨3413248,3705364⟩,
  ⟨3413197,3705317⟩,
  ⟨3413146,3705271⟩,
  ⟨3413095,3705225⟩,
  ⟨3413043,3705178⟩,
  ⟨3412992,3705132⟩
]

theorem screenA198400Block10912_10944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10912 screenA198400Boundary10944 screenA198400Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10912 screenA198400Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10944_10976 : List CellEndpoint := [
  ⟨3412941,3705086⟩,
  ⟨3412890,3705039⟩,
  ⟨3412839,3704993⟩,
  ⟨3412788,3704947⟩,
  ⟨3412737,3704900⟩,
  ⟨3412685,3704854⟩,
  ⟨3412634,3704808⟩,
  ⟨3412583,3704761⟩,
  ⟨3412532,3704715⟩,
  ⟨3412481,3704669⟩,
  ⟨3412430,3704623⟩,
  ⟨3412379,3704576⟩,
  ⟨3412328,3704530⟩,
  ⟨3412277,3704484⟩,
  ⟨3412225,3704438⟩,
  ⟨3412174,3704391⟩,
  ⟨3412123,3704345⟩,
  ⟨3412072,3704299⟩,
  ⟨3412021,3704252⟩,
  ⟨3411970,3704206⟩,
  ⟨3411919,3704160⟩,
  ⟨3411868,3704114⟩,
  ⟨3411817,3704067⟩,
  ⟨3411766,3704021⟩,
  ⟨3411715,3703975⟩,
  ⟨3411664,3703929⟩,
  ⟨3411613,3703883⟩,
  ⟨3411561,3703836⟩,
  ⟨3411510,3703790⟩,
  ⟨3411459,3703744⟩,
  ⟨3411408,3703698⟩,
  ⟨3411357,3703651⟩
]

theorem screenA198400Block10944_10976 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10944 screenA198400Boundary10976 screenA198400Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10944 screenA198400Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10976_11008 : List CellEndpoint := [
  ⟨3411306,3703605⟩,
  ⟨3411255,3703559⟩,
  ⟨3411204,3703513⟩,
  ⟨3411153,3703467⟩,
  ⟨3411102,3703420⟩,
  ⟨3411051,3703374⟩,
  ⟨3411000,3703328⟩,
  ⟨3410949,3703282⟩,
  ⟨3410898,3703236⟩,
  ⟨3410847,3703190⟩,
  ⟨3410796,3703143⟩,
  ⟨3410745,3703097⟩,
  ⟨3410694,3703051⟩,
  ⟨3410643,3703005⟩,
  ⟨3410592,3702959⟩,
  ⟨3410541,3702913⟩,
  ⟨3410490,3702867⟩,
  ⟨3410439,3702820⟩,
  ⟨3410388,3702774⟩,
  ⟨3410337,3702728⟩,
  ⟨3410286,3702682⟩,
  ⟨3410235,3702636⟩,
  ⟨3410184,3702590⟩,
  ⟨3410134,3702544⟩,
  ⟨3410083,3702497⟩,
  ⟨3410032,3702451⟩,
  ⟨3409981,3702405⟩,
  ⟨3409930,3702359⟩,
  ⟨3409879,3702313⟩,
  ⟨3409828,3702267⟩,
  ⟨3409777,3702221⟩,
  ⟨3409726,3702175⟩
]

theorem screenA198400Block10976_11008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10976 screenA198400Boundary11008 screenA198400Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 10976 screenA198400Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11008_11040 : List CellEndpoint := [
  ⟨3409675,3702129⟩,
  ⟨3409624,3702083⟩,
  ⟨3409573,3702037⟩,
  ⟨3409522,3701990⟩,
  ⟨3409471,3701944⟩,
  ⟨3409421,3701898⟩,
  ⟨3409370,3701852⟩,
  ⟨3409319,3701806⟩,
  ⟨3409268,3701760⟩,
  ⟨3409217,3701714⟩,
  ⟨3409166,3701668⟩,
  ⟨3409115,3701622⟩,
  ⟨3409064,3701576⟩,
  ⟨3409013,3701530⟩,
  ⟨3408963,3701484⟩,
  ⟨3408912,3701438⟩,
  ⟨3408861,3701392⟩,
  ⟨3408810,3701346⟩,
  ⟨3408759,3701300⟩,
  ⟨3408708,3701254⟩,
  ⟨3408657,3701208⟩,
  ⟨3408606,3701162⟩,
  ⟨3408556,3701116⟩,
  ⟨3408505,3701070⟩,
  ⟨3408454,3701024⟩,
  ⟨3408403,3700978⟩,
  ⟨3408352,3700932⟩,
  ⟨3408301,3700886⟩,
  ⟨3408251,3700840⟩,
  ⟨3408200,3700794⟩,
  ⟨3408149,3700748⟩,
  ⟨3408098,3700702⟩
]

theorem screenA198400Block11008_11040 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11008 screenA198400Boundary11040 screenA198400Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11008 screenA198400Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11040_11072 : List CellEndpoint := [
  ⟨3408047,3700656⟩,
  ⟨3407997,3700610⟩,
  ⟨3407946,3700564⟩,
  ⟨3407895,3700518⟩,
  ⟨3407844,3700472⟩,
  ⟨3407793,3700426⟩,
  ⟨3407743,3700380⟩,
  ⟨3407692,3700334⟩,
  ⟨3407641,3700288⟩,
  ⟨3407590,3700242⟩,
  ⟨3407539,3700196⟩,
  ⟨3407489,3700150⟩,
  ⟨3407438,3700105⟩,
  ⟨3407387,3700059⟩,
  ⟨3407336,3700013⟩,
  ⟨3407286,3699967⟩,
  ⟨3407235,3699921⟩,
  ⟨3407184,3699875⟩,
  ⟨3407133,3699829⟩,
  ⟨3407083,3699783⟩,
  ⟨3407032,3699737⟩,
  ⟨3406981,3699691⟩,
  ⟨3406930,3699645⟩,
  ⟨3406880,3699600⟩,
  ⟨3406829,3699554⟩,
  ⟨3406778,3699508⟩,
  ⟨3406728,3699462⟩,
  ⟨3406677,3699416⟩,
  ⟨3406626,3699370⟩,
  ⟨3406575,3699324⟩,
  ⟨3406525,3699279⟩,
  ⟨3406474,3699233⟩
]

theorem screenA198400Block11040_11072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11040 screenA198400Boundary11072 screenA198400Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11040 screenA198400Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11072_11104 : List CellEndpoint := [
  ⟨3406423,3699187⟩,
  ⟨3406373,3699141⟩,
  ⟨3406322,3699095⟩,
  ⟨3406271,3699049⟩,
  ⟨3406221,3699003⟩,
  ⟨3406170,3698958⟩,
  ⟨3406119,3698912⟩,
  ⟨3406069,3698866⟩,
  ⟨3406018,3698820⟩,
  ⟨3405967,3698774⟩,
  ⟨3405917,3698728⟩,
  ⟨3405866,3698683⟩,
  ⟨3405815,3698637⟩,
  ⟨3405765,3698591⟩,
  ⟨3405714,3698545⟩,
  ⟨3405663,3698499⟩,
  ⟨3405613,3698454⟩,
  ⟨3405562,3698408⟩,
  ⟨3405512,3698362⟩,
  ⟨3405461,3698316⟩,
  ⟨3405410,3698271⟩,
  ⟨3405360,3698225⟩,
  ⟨3405309,3698179⟩,
  ⟨3405259,3698133⟩,
  ⟨3405208,3698087⟩,
  ⟨3405157,3698042⟩,
  ⟨3405107,3697996⟩,
  ⟨3405056,3697950⟩,
  ⟨3405006,3697904⟩,
  ⟨3404955,3697859⟩,
  ⟨3404904,3697813⟩,
  ⟨3404854,3697767⟩
]

theorem screenA198400Block11072_11104 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11072 screenA198400Boundary11104 screenA198400Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11072 screenA198400Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11104_11136 : List CellEndpoint := [
  ⟨3404803,3697721⟩,
  ⟨3404753,3697676⟩,
  ⟨3404702,3697630⟩,
  ⟨3404651,3697584⟩,
  ⟨3404601,3697539⟩,
  ⟨3404550,3697493⟩,
  ⟨3404500,3697447⟩,
  ⟨3404449,3697401⟩,
  ⟨3404399,3697356⟩,
  ⟨3404348,3697310⟩,
  ⟨3404298,3697264⟩,
  ⟨3404247,3697219⟩,
  ⟨3404197,3697173⟩,
  ⟨3404146,3697127⟩,
  ⟨3404096,3697082⟩,
  ⟨3404045,3697036⟩,
  ⟨3403995,3696990⟩,
  ⟨3403944,3696944⟩,
  ⟨3403893,3696899⟩,
  ⟨3403843,3696853⟩,
  ⟨3403792,3696807⟩,
  ⟨3403742,3696762⟩,
  ⟨3403691,3696716⟩,
  ⟨3403641,3696671⟩,
  ⟨3403591,3696625⟩,
  ⟨3403540,3696579⟩,
  ⟨3403490,3696534⟩,
  ⟨3403439,3696488⟩,
  ⟨3403389,3696442⟩,
  ⟨3403338,3696397⟩,
  ⟨3403288,3696351⟩,
  ⟨3403237,3696305⟩
]

theorem screenA198400Block11104_11136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11104 screenA198400Boundary11136 screenA198400Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11104 screenA198400Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11136_11168 : List CellEndpoint := [
  ⟨3403187,3696260⟩,
  ⟨3403136,3696214⟩,
  ⟨3403086,3696169⟩,
  ⟨3403035,3696123⟩,
  ⟨3402985,3696077⟩,
  ⟨3402934,3696032⟩,
  ⟨3402884,3695986⟩,
  ⟨3402833,3695941⟩,
  ⟨3402783,3695895⟩,
  ⟨3402733,3695849⟩,
  ⟨3402682,3695804⟩,
  ⟨3402632,3695758⟩,
  ⟨3402581,3695713⟩,
  ⟨3402531,3695667⟩,
  ⟨3402480,3695621⟩,
  ⟨3402430,3695576⟩,
  ⟨3402380,3695530⟩,
  ⟨3402329,3695485⟩,
  ⟨3402279,3695439⟩,
  ⟨3402228,3695394⟩,
  ⟨3402178,3695348⟩,
  ⟨3402128,3695303⟩,
  ⟨3402077,3695257⟩,
  ⟨3402027,3695212⟩,
  ⟨3401976,3695166⟩,
  ⟨3401926,3695120⟩,
  ⟨3401876,3695075⟩,
  ⟨3401825,3695029⟩,
  ⟨3401775,3694984⟩,
  ⟨3401725,3694938⟩,
  ⟨3401674,3694893⟩,
  ⟨3401624,3694847⟩
]

theorem screenA198400Block11136_11168 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11136 screenA198400Boundary11168 screenA198400Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11136 screenA198400Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11168_11200 : List CellEndpoint := [
  ⟨3401573,3694802⟩,
  ⟨3401523,3694756⟩,
  ⟨3401473,3694711⟩,
  ⟨3401422,3694665⟩,
  ⟨3401372,3694620⟩,
  ⟨3401322,3694574⟩,
  ⟨3401271,3694529⟩,
  ⟨3401221,3694483⟩,
  ⟨3401171,3694438⟩,
  ⟨3401120,3694392⟩,
  ⟨3401070,3694347⟩,
  ⟨3401020,3694301⟩,
  ⟨3400970,3694256⟩,
  ⟨3400919,3694211⟩,
  ⟨3400869,3694165⟩,
  ⟨3400819,3694120⟩,
  ⟨3400768,3694074⟩,
  ⟨3400718,3694029⟩,
  ⟨3400668,3693983⟩,
  ⟨3400617,3693938⟩,
  ⟨3400567,3693892⟩,
  ⟨3400517,3693847⟩,
  ⟨3400467,3693802⟩,
  ⟨3400416,3693756⟩,
  ⟨3400366,3693711⟩,
  ⟨3400316,3693665⟩,
  ⟨3400265,3693620⟩,
  ⟨3400215,3693575⟩,
  ⟨3400165,3693529⟩,
  ⟨3400115,3693484⟩,
  ⟨3400064,3693438⟩,
  ⟨3400014,3693393⟩
]

theorem screenA198400Block11168_11200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11168 screenA198400Boundary11200 screenA198400Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11168 screenA198400Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11200_11232 : List CellEndpoint := [
  ⟨3399964,3693348⟩,
  ⟨3399914,3693302⟩,
  ⟨3399863,3693257⟩,
  ⟨3399813,3693211⟩,
  ⟨3399763,3693166⟩,
  ⟨3399713,3693121⟩,
  ⟨3399663,3693075⟩,
  ⟨3399612,3693030⟩,
  ⟨3399562,3692985⟩,
  ⟨3399512,3692939⟩,
  ⟨3399462,3692894⟩,
  ⟨3399411,3692848⟩,
  ⟨3399361,3692803⟩,
  ⟨3399311,3692758⟩,
  ⟨3399261,3692712⟩,
  ⟨3399211,3692667⟩,
  ⟨3399161,3692622⟩,
  ⟨3399110,3692576⟩,
  ⟨3399060,3692531⟩,
  ⟨3399010,3692486⟩,
  ⟨3398960,3692440⟩,
  ⟨3398910,3692395⟩,
  ⟨3398860,3692350⟩,
  ⟨3398809,3692304⟩,
  ⟨3398759,3692259⟩,
  ⟨3398709,3692214⟩,
  ⟨3398659,3692169⟩,
  ⟨3398609,3692123⟩,
  ⟨3398559,3692078⟩,
  ⟨3398508,3692033⟩,
  ⟨3398458,3691987⟩,
  ⟨3398408,3691942⟩
]

theorem screenA198400Block11200_11232 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11200 screenA198400Boundary11232 screenA198400Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11200 screenA198400Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows11232_11264 : List CellEndpoint := [
  ⟨3398358,3691897⟩,
  ⟨3398308,3691852⟩,
  ⟨3398258,3691806⟩,
  ⟨3398208,3691761⟩,
  ⟨3398158,3691716⟩,
  ⟨3398108,3691671⟩,
  ⟨3398057,3691625⟩,
  ⟨3398007,3691580⟩,
  ⟨3397957,3691535⟩,
  ⟨3397907,3691490⟩,
  ⟨3397857,3691444⟩,
  ⟨3397807,3691399⟩,
  ⟨3397757,3691354⟩,
  ⟨3397707,3691309⟩,
  ⟨3397657,3691263⟩,
  ⟨3397607,3691218⟩,
  ⟨3397557,3691173⟩,
  ⟨3397506,3691128⟩,
  ⟨3397456,3691082⟩,
  ⟨3397406,3691037⟩,
  ⟨3397356,3690992⟩,
  ⟨3397306,3690947⟩,
  ⟨3397256,3690902⟩,
  ⟨3397206,3690856⟩,
  ⟨3397156,3690811⟩,
  ⟨3397106,3690766⟩,
  ⟨3397056,3690721⟩,
  ⟨3397006,3690676⟩,
  ⟨3396956,3690631⟩,
  ⟨3396906,3690585⟩,
  ⟨3396856,3690540⟩,
  ⟨3396806,3690495⟩
]

theorem screenA198400Block11232_11264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11232 screenA198400Boundary11264 screenA198400Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 11232 screenA198400Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows10752_10816 : List CellEndpoint := screenA198400Rows10752_10784++screenA198400Rows10784_10816
theorem screenA198400Block10752_10816 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10752 screenA198400Boundary10816 screenA198400Rows10752_10816 :=
  screenA198400Block10752_10784.append screenA198400Block10784_10816

def screenA198400Rows10816_10880 : List CellEndpoint := screenA198400Rows10816_10848++screenA198400Rows10848_10880
theorem screenA198400Block10816_10880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10816 screenA198400Boundary10880 screenA198400Rows10816_10880 :=
  screenA198400Block10816_10848.append screenA198400Block10848_10880

def screenA198400Rows10752_10880 : List CellEndpoint := screenA198400Rows10752_10816++screenA198400Rows10816_10880
theorem screenA198400Block10752_10880 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10752 screenA198400Boundary10880 screenA198400Rows10752_10880 :=
  screenA198400Block10752_10816.append screenA198400Block10816_10880

def screenA198400Rows10880_10944 : List CellEndpoint := screenA198400Rows10880_10912++screenA198400Rows10912_10944
theorem screenA198400Block10880_10944 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10880 screenA198400Boundary10944 screenA198400Rows10880_10944 :=
  screenA198400Block10880_10912.append screenA198400Block10912_10944

def screenA198400Rows10944_11008 : List CellEndpoint := screenA198400Rows10944_10976++screenA198400Rows10976_11008
theorem screenA198400Block10944_11008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10944 screenA198400Boundary11008 screenA198400Rows10944_11008 :=
  screenA198400Block10944_10976.append screenA198400Block10976_11008

def screenA198400Rows10880_11008 : List CellEndpoint := screenA198400Rows10880_10944++screenA198400Rows10944_11008
theorem screenA198400Block10880_11008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10880 screenA198400Boundary11008 screenA198400Rows10880_11008 :=
  screenA198400Block10880_10944.append screenA198400Block10944_11008

def screenA198400Rows10752_11008 : List CellEndpoint := screenA198400Rows10752_10880++screenA198400Rows10880_11008
theorem screenA198400Block10752_11008 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10752 screenA198400Boundary11008 screenA198400Rows10752_11008 :=
  screenA198400Block10752_10880.append screenA198400Block10880_11008

def screenA198400Rows11008_11072 : List CellEndpoint := screenA198400Rows11008_11040++screenA198400Rows11040_11072
theorem screenA198400Block11008_11072 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11008 screenA198400Boundary11072 screenA198400Rows11008_11072 :=
  screenA198400Block11008_11040.append screenA198400Block11040_11072

def screenA198400Rows11072_11136 : List CellEndpoint := screenA198400Rows11072_11104++screenA198400Rows11104_11136
theorem screenA198400Block11072_11136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11072 screenA198400Boundary11136 screenA198400Rows11072_11136 :=
  screenA198400Block11072_11104.append screenA198400Block11104_11136

def screenA198400Rows11008_11136 : List CellEndpoint := screenA198400Rows11008_11072++screenA198400Rows11072_11136
theorem screenA198400Block11008_11136 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11008 screenA198400Boundary11136 screenA198400Rows11008_11136 :=
  screenA198400Block11008_11072.append screenA198400Block11072_11136

def screenA198400Rows11136_11200 : List CellEndpoint := screenA198400Rows11136_11168++screenA198400Rows11168_11200
theorem screenA198400Block11136_11200 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11136 screenA198400Boundary11200 screenA198400Rows11136_11200 :=
  screenA198400Block11136_11168.append screenA198400Block11168_11200

def screenA198400Rows11200_11264 : List CellEndpoint := screenA198400Rows11200_11232++screenA198400Rows11232_11264
theorem screenA198400Block11200_11264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11200 screenA198400Boundary11264 screenA198400Rows11200_11264 :=
  screenA198400Block11200_11232.append screenA198400Block11232_11264

def screenA198400Rows11136_11264 : List CellEndpoint := screenA198400Rows11136_11200++screenA198400Rows11200_11264
theorem screenA198400Block11136_11264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11136 screenA198400Boundary11264 screenA198400Rows11136_11264 :=
  screenA198400Block11136_11200.append screenA198400Block11200_11264

def screenA198400Rows11008_11264 : List CellEndpoint := screenA198400Rows11008_11136++screenA198400Rows11136_11264
theorem screenA198400Block11008_11264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary11008 screenA198400Boundary11264 screenA198400Rows11008_11264 :=
  screenA198400Block11008_11136.append screenA198400Block11136_11264

def screenA198400Rows10752_11264 : List CellEndpoint := screenA198400Rows10752_11008++screenA198400Rows11008_11264
theorem screenA198400Block10752_11264 : GridCertificateBlock screenA198400Parameters screenA198400Boundary10752 screenA198400Boundary11264 screenA198400Rows10752_11264 :=
  screenA198400Block10752_11008.append screenA198400Block11008_11264

end V8.RealModel.ScreenGrid
