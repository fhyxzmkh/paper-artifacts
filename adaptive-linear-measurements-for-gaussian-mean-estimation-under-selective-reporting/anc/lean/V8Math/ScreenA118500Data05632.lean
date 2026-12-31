import V8Math.ScreenA118500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA118500Rows05632_05664 : List CellEndpoint := [
  ⟨3622173,3897223⟩,
  ⟨3622081,3897137⟩,
  ⟨3621989,3897051⟩,
  ⟨3621897,3896965⟩,
  ⟨3621805,3896879⟩,
  ⟨3621713,3896793⟩,
  ⟨3621621,3896708⟩,
  ⟨3621530,3896622⟩,
  ⟨3621438,3896536⟩,
  ⟨3621346,3896450⟩,
  ⟨3621254,3896364⟩,
  ⟨3621162,3896278⟩,
  ⟨3621070,3896192⟩,
  ⟨3620979,3896106⟩,
  ⟨3620887,3896020⟩,
  ⟨3620795,3895935⟩,
  ⟨3620703,3895849⟩,
  ⟨3620612,3895763⟩,
  ⟨3620520,3895677⟩,
  ⟨3620428,3895591⟩,
  ⟨3620337,3895506⟩,
  ⟨3620245,3895420⟩,
  ⟨3620153,3895334⟩,
  ⟨3620062,3895248⟩,
  ⟨3619970,3895163⟩,
  ⟨3619878,3895077⟩,
  ⟨3619787,3894991⟩,
  ⟨3619695,3894906⟩,
  ⟨3619604,3894820⟩,
  ⟨3619512,3894734⟩,
  ⟨3619421,3894649⟩,
  ⟨3619329,3894563⟩
]

theorem screenA118500Block05632_05664 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05632 screenA118500Boundary05664 screenA118500Rows05632_05664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5632 screenA118500Rows05632_05664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05664_05696 : List CellEndpoint := [
  ⟨3619238,3894477⟩,
  ⟨3619146,3894392⟩,
  ⟨3619055,3894306⟩,
  ⟨3618963,3894221⟩,
  ⟨3618872,3894135⟩,
  ⟨3618780,3894050⟩,
  ⟨3618689,3893964⟩,
  ⟨3618597,3893879⟩,
  ⟨3618506,3893793⟩,
  ⟨3618415,3893708⟩,
  ⟨3618323,3893622⟩,
  ⟨3618232,3893537⟩,
  ⟨3618141,3893451⟩,
  ⟨3618049,3893366⟩,
  ⟨3617958,3893280⟩,
  ⟨3617867,3893195⟩,
  ⟨3617775,3893110⟩,
  ⟨3617684,3893024⟩,
  ⟨3617593,3892939⟩,
  ⟨3617502,3892853⟩,
  ⟨3617410,3892768⟩,
  ⟨3617319,3892683⟩,
  ⟨3617228,3892597⟩,
  ⟨3617137,3892512⟩,
  ⟨3617045,3892427⟩,
  ⟨3616954,3892342⟩,
  ⟨3616863,3892256⟩,
  ⟨3616772,3892171⟩,
  ⟨3616681,3892086⟩,
  ⟨3616590,3892001⟩,
  ⟨3616499,3891915⟩,
  ⟨3616408,3891830⟩
]

theorem screenA118500Block05664_05696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05664 screenA118500Boundary05696 screenA118500Rows05664_05696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5664 screenA118500Rows05664_05696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05696_05728 : List CellEndpoint := [
  ⟨3616317,3891745⟩,
  ⟨3616226,3891660⟩,
  ⟨3616135,3891575⟩,
  ⟨3616043,3891490⟩,
  ⟨3615952,3891404⟩,
  ⟨3615861,3891319⟩,
  ⟨3615770,3891234⟩,
  ⟨3615680,3891149⟩,
  ⟨3615589,3891064⟩,
  ⟨3615498,3890979⟩,
  ⟨3615407,3890894⟩,
  ⟨3615316,3890809⟩,
  ⟨3615225,3890724⟩,
  ⟨3615134,3890639⟩,
  ⟨3615043,3890554⟩,
  ⟨3614952,3890469⟩,
  ⟨3614861,3890384⟩,
  ⟨3614771,3890299⟩,
  ⟨3614680,3890214⟩,
  ⟨3614589,3890129⟩,
  ⟨3614498,3890044⟩,
  ⟨3614407,3889959⟩,
  ⟨3614317,3889874⟩,
  ⟨3614226,3889790⟩,
  ⟨3614135,3889705⟩,
  ⟨3614044,3889620⟩,
  ⟨3613954,3889535⟩,
  ⟨3613863,3889450⟩,
  ⟨3613772,3889365⟩,
  ⟨3613682,3889281⟩,
  ⟨3613591,3889196⟩,
  ⟨3613500,3889111⟩
]

theorem screenA118500Block05696_05728 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05696 screenA118500Boundary05728 screenA118500Rows05696_05728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5696 screenA118500Rows05696_05728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05728_05760 : List CellEndpoint := [
  ⟨3613410,3889026⟩,
  ⟨3613319,3888942⟩,
  ⟨3613229,3888857⟩,
  ⟨3613138,3888772⟩,
  ⟨3613047,3888687⟩,
  ⟨3612957,3888603⟩,
  ⟨3612866,3888518⟩,
  ⟨3612776,3888433⟩,
  ⟨3612685,3888349⟩,
  ⟨3612595,3888264⟩,
  ⟨3612504,3888179⟩,
  ⟨3612414,3888095⟩,
  ⟨3612323,3888010⟩,
  ⟨3612233,3887926⟩,
  ⟨3612142,3887841⟩,
  ⟨3612052,3887757⟩,
  ⟨3611962,3887672⟩,
  ⟨3611871,3887587⟩,
  ⟨3611781,3887503⟩,
  ⟨3611690,3887418⟩,
  ⟨3611600,3887334⟩,
  ⟨3611510,3887249⟩,
  ⟨3611419,3887165⟩,
  ⟨3611329,3887081⟩,
  ⟨3611239,3886996⟩,
  ⟨3611149,3886912⟩,
  ⟨3611058,3886827⟩,
  ⟨3610968,3886743⟩,
  ⟨3610878,3886658⟩,
  ⟨3610788,3886574⟩,
  ⟨3610697,3886490⟩,
  ⟨3610607,3886405⟩
]

theorem screenA118500Block05728_05760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05728 screenA118500Boundary05760 screenA118500Rows05728_05760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5728 screenA118500Rows05728_05760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05760_05792 : List CellEndpoint := [
  ⟨3610517,3886321⟩,
  ⟨3610427,3886237⟩,
  ⟨3610337,3886152⟩,
  ⟨3610246,3886068⟩,
  ⟨3610156,3885984⟩,
  ⟨3610066,3885900⟩,
  ⟨3609976,3885815⟩,
  ⟨3609886,3885731⟩,
  ⟨3609796,3885647⟩,
  ⟨3609706,3885563⟩,
  ⟨3609616,3885478⟩,
  ⟨3609526,3885394⟩,
  ⟨3609436,3885310⟩,
  ⟨3609346,3885226⟩,
  ⟨3609256,3885142⟩,
  ⟨3609166,3885058⟩,
  ⟨3609076,3884973⟩,
  ⟨3608986,3884889⟩,
  ⟨3608896,3884805⟩,
  ⟨3608806,3884721⟩,
  ⟨3608716,3884637⟩,
  ⟨3608626,3884553⟩,
  ⟨3608536,3884469⟩,
  ⟨3608446,3884385⟩,
  ⟨3608356,3884301⟩,
  ⟨3608266,3884217⟩,
  ⟨3608177,3884133⟩,
  ⟨3608087,3884049⟩,
  ⟨3607997,3883965⟩,
  ⟨3607907,3883881⟩,
  ⟨3607817,3883797⟩,
  ⟨3607728,3883713⟩
]

theorem screenA118500Block05760_05792 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05760 screenA118500Boundary05792 screenA118500Rows05760_05792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5760 screenA118500Rows05760_05792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05792_05824 : List CellEndpoint := [
  ⟨3607638,3883629⟩,
  ⟨3607548,3883545⟩,
  ⟨3607458,3883461⟩,
  ⟨3607369,3883377⟩,
  ⟨3607279,3883293⟩,
  ⟨3607189,3883210⟩,
  ⟨3607100,3883126⟩,
  ⟨3607010,3883042⟩,
  ⟨3606920,3882958⟩,
  ⟨3606831,3882874⟩,
  ⟨3606741,3882791⟩,
  ⟨3606651,3882707⟩,
  ⟨3606562,3882623⟩,
  ⟨3606472,3882539⟩,
  ⟨3606383,3882455⟩,
  ⟨3606293,3882372⟩,
  ⟨3606204,3882288⟩,
  ⟨3606114,3882204⟩,
  ⟨3606024,3882121⟩,
  ⟨3605935,3882037⟩,
  ⟨3605845,3881953⟩,
  ⟨3605756,3881870⟩,
  ⟨3605666,3881786⟩,
  ⟨3605577,3881702⟩,
  ⟨3605488,3881619⟩,
  ⟨3605398,3881535⟩,
  ⟨3605309,3881452⟩,
  ⟨3605219,3881368⟩,
  ⟨3605130,3881284⟩,
  ⟨3605041,3881201⟩,
  ⟨3604951,3881117⟩,
  ⟨3604862,3881034⟩
]

theorem screenA118500Block05792_05824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05792 screenA118500Boundary05824 screenA118500Rows05792_05824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5792 screenA118500Rows05792_05824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05824_05856 : List CellEndpoint := [
  ⟨3604773,3880950⟩,
  ⟨3604683,3880867⟩,
  ⟨3604594,3880783⟩,
  ⟨3604505,3880700⟩,
  ⟨3604415,3880616⟩,
  ⟨3604326,3880533⟩,
  ⟨3604237,3880449⟩,
  ⟨3604148,3880366⟩,
  ⟨3604058,3880283⟩,
  ⟨3603969,3880199⟩,
  ⟨3603880,3880116⟩,
  ⟨3603791,3880032⟩,
  ⟨3603702,3879949⟩,
  ⟨3603612,3879866⟩,
  ⟨3603523,3879782⟩,
  ⟨3603434,3879699⟩,
  ⟨3603345,3879616⟩,
  ⟨3603256,3879532⟩,
  ⟨3603167,3879449⟩,
  ⟨3603078,3879366⟩,
  ⟨3602989,3879283⟩,
  ⟨3602900,3879199⟩,
  ⟨3602810,3879116⟩,
  ⟨3602721,3879033⟩,
  ⟨3602632,3878950⟩,
  ⟨3602543,3878867⟩,
  ⟨3602454,3878783⟩,
  ⟨3602365,3878700⟩,
  ⟨3602276,3878617⟩,
  ⟨3602188,3878534⟩,
  ⟨3602099,3878451⟩,
  ⟨3602010,3878368⟩
]

theorem screenA118500Block05824_05856 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05824 screenA118500Boundary05856 screenA118500Rows05824_05856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5824 screenA118500Rows05824_05856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05856_05888 : List CellEndpoint := [
  ⟨3601921,3878284⟩,
  ⟨3601832,3878201⟩,
  ⟨3601743,3878118⟩,
  ⟨3601654,3878035⟩,
  ⟨3601565,3877952⟩,
  ⟨3601476,3877869⟩,
  ⟨3601388,3877786⟩,
  ⟨3601299,3877703⟩,
  ⟨3601210,3877620⟩,
  ⟨3601121,3877537⟩,
  ⟨3601032,3877454⟩,
  ⟨3600944,3877371⟩,
  ⟨3600855,3877288⟩,
  ⟨3600766,3877205⟩,
  ⟨3600677,3877122⟩,
  ⟨3600589,3877039⟩,
  ⟨3600500,3876956⟩,
  ⟨3600411,3876874⟩,
  ⟨3600323,3876791⟩,
  ⟨3600234,3876708⟩,
  ⟨3600145,3876625⟩,
  ⟨3600057,3876542⟩,
  ⟨3599968,3876459⟩,
  ⟨3599879,3876376⟩,
  ⟨3599791,3876294⟩,
  ⟨3599702,3876211⟩,
  ⟨3599614,3876128⟩,
  ⟨3599525,3876045⟩,
  ⟨3599436,3875963⟩,
  ⟨3599348,3875880⟩,
  ⟨3599259,3875797⟩,
  ⟨3599171,3875714⟩
]

theorem screenA118500Block05856_05888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05856 screenA118500Boundary05888 screenA118500Rows05856_05888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5856 screenA118500Rows05856_05888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05888_05920 : List CellEndpoint := [
  ⟨3599082,3875632⟩,
  ⟨3598994,3875549⟩,
  ⟨3598905,3875466⟩,
  ⟨3598817,3875384⟩,
  ⟨3598728,3875301⟩,
  ⟨3598640,3875218⟩,
  ⟨3598552,3875136⟩,
  ⟨3598463,3875053⟩,
  ⟨3598375,3874970⟩,
  ⟨3598286,3874888⟩,
  ⟨3598198,3874805⟩,
  ⟨3598110,3874723⟩,
  ⟨3598021,3874640⟩,
  ⟨3597933,3874558⟩,
  ⟨3597845,3874475⟩,
  ⟨3597756,3874392⟩,
  ⟨3597668,3874310⟩,
  ⟨3597580,3874227⟩,
  ⟨3597492,3874145⟩,
  ⟨3597403,3874063⟩,
  ⟨3597315,3873980⟩,
  ⟨3597227,3873898⟩,
  ⟨3597139,3873815⟩,
  ⟨3597050,3873733⟩,
  ⟨3596962,3873650⟩,
  ⟨3596874,3873568⟩,
  ⟨3596786,3873486⟩,
  ⟨3596698,3873403⟩,
  ⟨3596610,3873321⟩,
  ⟨3596521,3873238⟩,
  ⟨3596433,3873156⟩,
  ⟨3596345,3873074⟩
]

theorem screenA118500Block05888_05920 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05888 screenA118500Boundary05920 screenA118500Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5888 screenA118500Rows05888_05920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05920_05952 : List CellEndpoint := [
  ⟨3596257,3872991⟩,
  ⟨3596169,3872909⟩,
  ⟨3596081,3872827⟩,
  ⟨3595993,3872745⟩,
  ⟨3595905,3872662⟩,
  ⟨3595817,3872580⟩,
  ⟨3595729,3872498⟩,
  ⟨3595641,3872416⟩,
  ⟨3595553,3872333⟩,
  ⟨3595465,3872251⟩,
  ⟨3595377,3872169⟩,
  ⟨3595289,3872087⟩,
  ⟨3595201,3872005⟩,
  ⟨3595113,3871923⟩,
  ⟨3595025,3871840⟩,
  ⟨3594937,3871758⟩,
  ⟨3594850,3871676⟩,
  ⟨3594762,3871594⟩,
  ⟨3594674,3871512⟩,
  ⟨3594586,3871430⟩,
  ⟨3594498,3871348⟩,
  ⟨3594410,3871266⟩,
  ⟨3594322,3871184⟩,
  ⟨3594235,3871102⟩,
  ⟨3594147,3871020⟩,
  ⟨3594059,3870938⟩,
  ⟨3593971,3870856⟩,
  ⟨3593884,3870774⟩,
  ⟨3593796,3870692⟩,
  ⟨3593708,3870610⟩,
  ⟨3593621,3870528⟩,
  ⟨3593533,3870446⟩
]

theorem screenA118500Block05920_05952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05920 screenA118500Boundary05952 screenA118500Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5920 screenA118500Rows05920_05952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05952_05984 : List CellEndpoint := [
  ⟨3593445,3870364⟩,
  ⟨3593357,3870282⟩,
  ⟨3593270,3870200⟩,
  ⟨3593182,3870118⟩,
  ⟨3593095,3870036⟩,
  ⟨3593007,3869955⟩,
  ⟨3592919,3869873⟩,
  ⟨3592832,3869791⟩,
  ⟨3592744,3869709⟩,
  ⟨3592657,3869627⟩,
  ⟨3592569,3869545⟩,
  ⟨3592481,3869464⟩,
  ⟨3592394,3869382⟩,
  ⟨3592306,3869300⟩,
  ⟨3592219,3869218⟩,
  ⟨3592131,3869137⟩,
  ⟨3592044,3869055⟩,
  ⟨3591957,3868973⟩,
  ⟨3591869,3868892⟩,
  ⟨3591782,3868810⟩,
  ⟨3591694,3868728⟩,
  ⟨3591607,3868647⟩,
  ⟨3591519,3868565⟩,
  ⟨3591432,3868483⟩,
  ⟨3591345,3868402⟩,
  ⟨3591257,3868320⟩,
  ⟨3591170,3868238⟩,
  ⟨3591083,3868157⟩,
  ⟨3590995,3868075⟩,
  ⟨3590908,3867994⟩,
  ⟨3590821,3867912⟩,
  ⟨3590733,3867831⟩
]

theorem screenA118500Block05952_05984 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05952 screenA118500Boundary05984 screenA118500Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5952 screenA118500Rows05952_05984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05984_06016 : List CellEndpoint := [
  ⟨3590646,3867749⟩,
  ⟨3590559,3867667⟩,
  ⟨3590472,3867586⟩,
  ⟨3590384,3867504⟩,
  ⟨3590297,3867423⟩,
  ⟨3590210,3867342⟩,
  ⟨3590123,3867260⟩,
  ⟨3590035,3867179⟩,
  ⟨3589948,3867097⟩,
  ⟨3589861,3867016⟩,
  ⟨3589774,3866934⟩,
  ⟨3589687,3866853⟩,
  ⟨3589600,3866772⟩,
  ⟨3589513,3866690⟩,
  ⟨3589425,3866609⟩,
  ⟨3589338,3866528⟩,
  ⟨3589251,3866446⟩,
  ⟨3589164,3866365⟩,
  ⟨3589077,3866284⟩,
  ⟨3588990,3866202⟩,
  ⟨3588903,3866121⟩,
  ⟨3588816,3866040⟩,
  ⟨3588729,3865958⟩,
  ⟨3588642,3865877⟩,
  ⟨3588555,3865796⟩,
  ⟨3588468,3865715⟩,
  ⟨3588381,3865633⟩,
  ⟨3588294,3865552⟩,
  ⟨3588207,3865471⟩,
  ⟨3588120,3865390⟩,
  ⟨3588033,3865309⟩,
  ⟨3587947,3865228⟩
]

theorem screenA118500Block05984_06016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05984 screenA118500Boundary06016 screenA118500Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 5984 screenA118500Rows05984_06016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06016_06048 : List CellEndpoint := [
  ⟨3587860,3865146⟩,
  ⟨3587773,3865065⟩,
  ⟨3587686,3864984⟩,
  ⟨3587599,3864903⟩,
  ⟨3587512,3864822⟩,
  ⟨3587426,3864741⟩,
  ⟨3587339,3864660⟩,
  ⟨3587252,3864579⟩,
  ⟨3587165,3864498⟩,
  ⟨3587078,3864417⟩,
  ⟨3586992,3864336⟩,
  ⟨3586905,3864255⟩,
  ⟨3586818,3864174⟩,
  ⟨3586731,3864093⟩,
  ⟨3586645,3864012⟩,
  ⟨3586558,3863931⟩,
  ⟨3586471,3863850⟩,
  ⟨3586385,3863769⟩,
  ⟨3586298,3863688⟩,
  ⟨3586211,3863607⟩,
  ⟨3586125,3863526⟩,
  ⟨3586038,3863445⟩,
  ⟨3585952,3863364⟩,
  ⟨3585865,3863283⟩,
  ⟨3585778,3863202⟩,
  ⟨3585692,3863122⟩,
  ⟨3585605,3863041⟩,
  ⟨3585519,3862960⟩,
  ⟨3585432,3862879⟩,
  ⟨3585346,3862798⟩,
  ⟨3585259,3862718⟩,
  ⟨3585173,3862637⟩
]

theorem screenA118500Block06016_06048 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06016 screenA118500Boundary06048 screenA118500Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6016 screenA118500Rows06016_06048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06048_06080 : List CellEndpoint := [
  ⟨3585086,3862556⟩,
  ⟨3585000,3862475⟩,
  ⟨3584913,3862395⟩,
  ⟨3584827,3862314⟩,
  ⟨3584740,3862233⟩,
  ⟨3584654,3862152⟩,
  ⟨3584568,3862072⟩,
  ⟨3584481,3861991⟩,
  ⟨3584395,3861910⟩,
  ⟨3584308,3861830⟩,
  ⟨3584222,3861749⟩,
  ⟨3584136,3861668⟩,
  ⟨3584049,3861588⟩,
  ⟨3583963,3861507⟩,
  ⟨3583877,3861427⟩,
  ⟨3583790,3861346⟩,
  ⟨3583704,3861265⟩,
  ⟨3583618,3861185⟩,
  ⟨3583532,3861104⟩,
  ⟨3583445,3861024⟩,
  ⟨3583359,3860943⟩,
  ⟨3583273,3860863⟩,
  ⟨3583187,3860782⟩,
  ⟨3583101,3860702⟩,
  ⟨3583014,3860621⟩,
  ⟨3582928,3860541⟩,
  ⟨3582842,3860460⟩,
  ⟨3582756,3860380⟩,
  ⟨3582670,3860299⟩,
  ⟨3582584,3860219⟩,
  ⟨3582497,3860139⟩,
  ⟨3582411,3860058⟩
]

theorem screenA118500Block06048_06080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06048 screenA118500Boundary06080 screenA118500Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6048 screenA118500Rows06048_06080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06080_06112 : List CellEndpoint := [
  ⟨3582325,3859978⟩,
  ⟨3582239,3859897⟩,
  ⟨3582153,3859817⟩,
  ⟨3582067,3859737⟩,
  ⟨3581981,3859656⟩,
  ⟨3581895,3859576⟩,
  ⟨3581809,3859496⟩,
  ⟨3581723,3859415⟩,
  ⟨3581637,3859335⟩,
  ⟨3581551,3859255⟩,
  ⟨3581465,3859175⟩,
  ⟨3581379,3859094⟩,
  ⟨3581293,3859014⟩,
  ⟨3581207,3858934⟩,
  ⟨3581121,3858854⟩,
  ⟨3581035,3858773⟩,
  ⟨3580949,3858693⟩,
  ⟨3580864,3858613⟩,
  ⟨3580778,3858533⟩,
  ⟨3580692,3858453⟩,
  ⟨3580606,3858372⟩,
  ⟨3580520,3858292⟩,
  ⟨3580434,3858212⟩,
  ⟨3580348,3858132⟩,
  ⟨3580263,3858052⟩,
  ⟨3580177,3857972⟩,
  ⟨3580091,3857892⟩,
  ⟨3580005,3857812⟩,
  ⟨3579920,3857732⟩,
  ⟨3579834,3857652⟩,
  ⟨3579748,3857572⟩,
  ⟨3579662,3857492⟩
]

theorem screenA118500Block06080_06112 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06080 screenA118500Boundary06112 screenA118500Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6080 screenA118500Rows06080_06112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows06112_06144 : List CellEndpoint := [
  ⟨3579577,3857412⟩,
  ⟨3579491,3857332⟩,
  ⟨3579405,3857252⟩,
  ⟨3579320,3857172⟩,
  ⟨3579234,3857092⟩,
  ⟨3579148,3857012⟩,
  ⟨3579063,3856932⟩,
  ⟨3578977,3856852⟩,
  ⟨3578891,3856772⟩,
  ⟨3578806,3856692⟩,
  ⟨3578720,3856612⟩,
  ⟨3578635,3856532⟩,
  ⟨3578549,3856452⟩,
  ⟨3578464,3856372⟩,
  ⟨3578378,3856293⟩,
  ⟨3578292,3856213⟩,
  ⟨3578207,3856133⟩,
  ⟨3578121,3856053⟩,
  ⟨3578036,3855973⟩,
  ⟨3577951,3855893⟩,
  ⟨3577865,3855814⟩,
  ⟨3577780,3855734⟩,
  ⟨3577694,3855654⟩,
  ⟨3577609,3855574⟩,
  ⟨3577523,3855495⟩,
  ⟨3577438,3855415⟩,
  ⟨3577353,3855335⟩,
  ⟨3577267,3855256⟩,
  ⟨3577182,3855176⟩,
  ⟨3577096,3855096⟩,
  ⟨3577011,3855016⟩,
  ⟨3576926,3854937⟩
]

theorem screenA118500Block06112_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06112 screenA118500Boundary06144 screenA118500Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 88000 100 92 1800000 6112 screenA118500Rows06112_06144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA118500Rows05632_05696 : List CellEndpoint := screenA118500Rows05632_05664++screenA118500Rows05664_05696
theorem screenA118500Block05632_05696 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05632 screenA118500Boundary05696 screenA118500Rows05632_05696 :=
  screenA118500Block05632_05664.append screenA118500Block05664_05696

def screenA118500Rows05696_05760 : List CellEndpoint := screenA118500Rows05696_05728++screenA118500Rows05728_05760
theorem screenA118500Block05696_05760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05696 screenA118500Boundary05760 screenA118500Rows05696_05760 :=
  screenA118500Block05696_05728.append screenA118500Block05728_05760

def screenA118500Rows05632_05760 : List CellEndpoint := screenA118500Rows05632_05696++screenA118500Rows05696_05760
theorem screenA118500Block05632_05760 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05632 screenA118500Boundary05760 screenA118500Rows05632_05760 :=
  screenA118500Block05632_05696.append screenA118500Block05696_05760

def screenA118500Rows05760_05824 : List CellEndpoint := screenA118500Rows05760_05792++screenA118500Rows05792_05824
theorem screenA118500Block05760_05824 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05760 screenA118500Boundary05824 screenA118500Rows05760_05824 :=
  screenA118500Block05760_05792.append screenA118500Block05792_05824

def screenA118500Rows05824_05888 : List CellEndpoint := screenA118500Rows05824_05856++screenA118500Rows05856_05888
theorem screenA118500Block05824_05888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05824 screenA118500Boundary05888 screenA118500Rows05824_05888 :=
  screenA118500Block05824_05856.append screenA118500Block05856_05888

def screenA118500Rows05760_05888 : List CellEndpoint := screenA118500Rows05760_05824++screenA118500Rows05824_05888
theorem screenA118500Block05760_05888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05760 screenA118500Boundary05888 screenA118500Rows05760_05888 :=
  screenA118500Block05760_05824.append screenA118500Block05824_05888

def screenA118500Rows05632_05888 : List CellEndpoint := screenA118500Rows05632_05760++screenA118500Rows05760_05888
theorem screenA118500Block05632_05888 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05632 screenA118500Boundary05888 screenA118500Rows05632_05888 :=
  screenA118500Block05632_05760.append screenA118500Block05760_05888

def screenA118500Rows05888_05952 : List CellEndpoint := screenA118500Rows05888_05920++screenA118500Rows05920_05952
theorem screenA118500Block05888_05952 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05888 screenA118500Boundary05952 screenA118500Rows05888_05952 :=
  screenA118500Block05888_05920.append screenA118500Block05920_05952

def screenA118500Rows05952_06016 : List CellEndpoint := screenA118500Rows05952_05984++screenA118500Rows05984_06016
theorem screenA118500Block05952_06016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05952 screenA118500Boundary06016 screenA118500Rows05952_06016 :=
  screenA118500Block05952_05984.append screenA118500Block05984_06016

def screenA118500Rows05888_06016 : List CellEndpoint := screenA118500Rows05888_05952++screenA118500Rows05952_06016
theorem screenA118500Block05888_06016 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05888 screenA118500Boundary06016 screenA118500Rows05888_06016 :=
  screenA118500Block05888_05952.append screenA118500Block05952_06016

def screenA118500Rows06016_06080 : List CellEndpoint := screenA118500Rows06016_06048++screenA118500Rows06048_06080
theorem screenA118500Block06016_06080 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06016 screenA118500Boundary06080 screenA118500Rows06016_06080 :=
  screenA118500Block06016_06048.append screenA118500Block06048_06080

def screenA118500Rows06080_06144 : List CellEndpoint := screenA118500Rows06080_06112++screenA118500Rows06112_06144
theorem screenA118500Block06080_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06080 screenA118500Boundary06144 screenA118500Rows06080_06144 :=
  screenA118500Block06080_06112.append screenA118500Block06112_06144

def screenA118500Rows06016_06144 : List CellEndpoint := screenA118500Rows06016_06080++screenA118500Rows06080_06144
theorem screenA118500Block06016_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary06016 screenA118500Boundary06144 screenA118500Rows06016_06144 :=
  screenA118500Block06016_06080.append screenA118500Block06080_06144

def screenA118500Rows05888_06144 : List CellEndpoint := screenA118500Rows05888_06016++screenA118500Rows06016_06144
theorem screenA118500Block05888_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05888 screenA118500Boundary06144 screenA118500Rows05888_06144 :=
  screenA118500Block05888_06016.append screenA118500Block06016_06144

def screenA118500Rows05632_06144 : List CellEndpoint := screenA118500Rows05632_05888++screenA118500Rows05888_06144
theorem screenA118500Block05632_06144 : GridCertificateBlock screenA118500Parameters screenA118500Boundary05632 screenA118500Boundary06144 screenA118500Rows05632_06144 :=
  screenA118500Block05632_05888.append screenA118500Block05888_06144

end V8.RealModel.ScreenGrid
