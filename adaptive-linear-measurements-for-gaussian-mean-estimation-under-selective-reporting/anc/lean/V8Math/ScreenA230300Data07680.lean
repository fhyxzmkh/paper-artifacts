import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows07680_07712 : List CellEndpoint := [
  ⟨3643619,3917559⟩,
  ⟨3643552,3917496⟩,
  ⟨3643484,3917434⟩,
  ⟨3643417,3917371⟩,
  ⟨3643350,3917308⟩,
  ⟨3643283,3917245⟩,
  ⟨3643215,3917183⟩,
  ⟨3643148,3917120⟩,
  ⟨3643081,3917057⟩,
  ⟨3643014,3916994⟩,
  ⟨3642946,3916932⟩,
  ⟨3642879,3916869⟩,
  ⟨3642812,3916806⟩,
  ⟨3642745,3916743⟩,
  ⟨3642678,3916681⟩,
  ⟨3642610,3916618⟩,
  ⟨3642543,3916555⟩,
  ⟨3642476,3916493⟩,
  ⟨3642409,3916430⟩,
  ⟨3642342,3916367⟩,
  ⟨3642275,3916305⟩,
  ⟨3642207,3916242⟩,
  ⟨3642140,3916179⟩,
  ⟨3642073,3916117⟩,
  ⟨3642006,3916054⟩,
  ⟨3641939,3915992⟩,
  ⟨3641872,3915929⟩,
  ⟨3641805,3915866⟩,
  ⟨3641738,3915804⟩,
  ⟨3641670,3915741⟩,
  ⟨3641603,3915679⟩,
  ⟨3641536,3915616⟩
]

theorem screenA230300Block07680_07712 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07680 screenA230300Boundary07712 screenA230300Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7680 screenA230300Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07712_07744 : List CellEndpoint := [
  ⟨3641469,3915553⟩,
  ⟨3641402,3915491⟩,
  ⟨3641335,3915428⟩,
  ⟨3641268,3915366⟩,
  ⟨3641201,3915303⟩,
  ⟨3641134,3915241⟩,
  ⟨3641067,3915178⟩,
  ⟨3641000,3915116⟩,
  ⟨3640933,3915053⟩,
  ⟨3640866,3914991⟩,
  ⟨3640799,3914928⟩,
  ⟨3640732,3914866⟩,
  ⟨3640665,3914803⟩,
  ⟨3640598,3914741⟩,
  ⟨3640531,3914678⟩,
  ⟨3640464,3914616⟩,
  ⟨3640397,3914553⟩,
  ⟨3640330,3914491⟩,
  ⟨3640263,3914428⟩,
  ⟨3640196,3914366⟩,
  ⟨3640129,3914304⟩,
  ⟨3640062,3914241⟩,
  ⟨3639995,3914179⟩,
  ⟨3639929,3914116⟩,
  ⟨3639862,3914054⟩,
  ⟨3639795,3913992⟩,
  ⟨3639728,3913929⟩,
  ⟨3639661,3913867⟩,
  ⟨3639594,3913804⟩,
  ⟨3639527,3913742⟩,
  ⟨3639460,3913680⟩,
  ⟨3639394,3913617⟩
]

theorem screenA230300Block07712_07744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07712 screenA230300Boundary07744 screenA230300Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7712 screenA230300Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07744_07776 : List CellEndpoint := [
  ⟨3639327,3913555⟩,
  ⟨3639260,3913493⟩,
  ⟨3639193,3913430⟩,
  ⟨3639126,3913368⟩,
  ⟨3639060,3913306⟩,
  ⟨3638993,3913244⟩,
  ⟨3638926,3913181⟩,
  ⟨3638859,3913119⟩,
  ⟨3638792,3913057⟩,
  ⟨3638726,3912994⟩,
  ⟨3638659,3912932⟩,
  ⟨3638592,3912870⟩,
  ⟨3638525,3912808⟩,
  ⟨3638459,3912745⟩,
  ⟨3638392,3912683⟩,
  ⟨3638325,3912621⟩,
  ⟨3638259,3912559⟩,
  ⟨3638192,3912496⟩,
  ⟨3638125,3912434⟩,
  ⟨3638058,3912372⟩,
  ⟨3637992,3912310⟩,
  ⟨3637925,3912248⟩,
  ⟨3637858,3912185⟩,
  ⟨3637792,3912123⟩,
  ⟨3637725,3912061⟩,
  ⟨3637658,3911999⟩,
  ⟨3637592,3911937⟩,
  ⟨3637525,3911875⟩,
  ⟨3637459,3911813⟩,
  ⟨3637392,3911750⟩,
  ⟨3637325,3911688⟩,
  ⟨3637259,3911626⟩
]

theorem screenA230300Block07744_07776 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07744 screenA230300Boundary07776 screenA230300Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7744 screenA230300Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07776_07808 : List CellEndpoint := [
  ⟨3637192,3911564⟩,
  ⟨3637126,3911502⟩,
  ⟨3637059,3911440⟩,
  ⟨3636992,3911378⟩,
  ⟨3636926,3911316⟩,
  ⟨3636859,3911254⟩,
  ⟨3636793,3911192⟩,
  ⟨3636726,3911130⟩,
  ⟨3636660,3911067⟩,
  ⟨3636593,3911005⟩,
  ⟨3636527,3910943⟩,
  ⟨3636460,3910881⟩,
  ⟨3636393,3910819⟩,
  ⟨3636327,3910757⟩,
  ⟨3636260,3910695⟩,
  ⟨3636194,3910633⟩,
  ⟨3636128,3910571⟩,
  ⟨3636061,3910509⟩,
  ⟨3635995,3910447⟩,
  ⟨3635928,3910385⟩,
  ⟨3635862,3910323⟩,
  ⟨3635795,3910261⟩,
  ⟨3635729,3910199⟩,
  ⟨3635662,3910138⟩,
  ⟨3635596,3910076⟩,
  ⟨3635530,3910014⟩,
  ⟨3635463,3909952⟩,
  ⟨3635397,3909890⟩,
  ⟨3635330,3909828⟩,
  ⟨3635264,3909766⟩,
  ⟨3635198,3909704⟩,
  ⟨3635131,3909642⟩
]

theorem screenA230300Block07776_07808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07776 screenA230300Boundary07808 screenA230300Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7776 screenA230300Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07808_07840 : List CellEndpoint := [
  ⟨3635065,3909580⟩,
  ⟨3634999,3909518⟩,
  ⟨3634932,3909457⟩,
  ⟨3634866,3909395⟩,
  ⟨3634799,3909333⟩,
  ⟨3634733,3909271⟩,
  ⟨3634667,3909209⟩,
  ⟨3634601,3909147⟩,
  ⟨3634534,3909086⟩,
  ⟨3634468,3909024⟩,
  ⟨3634402,3908962⟩,
  ⟨3634335,3908900⟩,
  ⟨3634269,3908838⟩,
  ⟨3634203,3908776⟩,
  ⟨3634136,3908715⟩,
  ⟨3634070,3908653⟩,
  ⟨3634004,3908591⟩,
  ⟨3633938,3908529⟩,
  ⟨3633871,3908468⟩,
  ⟨3633805,3908406⟩,
  ⟨3633739,3908344⟩,
  ⟨3633673,3908282⟩,
  ⟨3633607,3908221⟩,
  ⟨3633540,3908159⟩,
  ⟨3633474,3908097⟩,
  ⟨3633408,3908036⟩,
  ⟨3633342,3907974⟩,
  ⟨3633276,3907912⟩,
  ⟨3633209,3907850⟩,
  ⟨3633143,3907789⟩,
  ⟨3633077,3907727⟩,
  ⟨3633011,3907665⟩
]

theorem screenA230300Block07808_07840 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07808 screenA230300Boundary07840 screenA230300Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7808 screenA230300Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07840_07872 : List CellEndpoint := [
  ⟨3632945,3907604⟩,
  ⟨3632879,3907542⟩,
  ⟨3632813,3907481⟩,
  ⟨3632747,3907419⟩,
  ⟨3632680,3907357⟩,
  ⟨3632614,3907296⟩,
  ⟨3632548,3907234⟩,
  ⟨3632482,3907172⟩,
  ⟨3632416,3907111⟩,
  ⟨3632350,3907049⟩,
  ⟨3632284,3906988⟩,
  ⟨3632218,3906926⟩,
  ⟨3632152,3906864⟩,
  ⟨3632086,3906803⟩,
  ⟨3632020,3906741⟩,
  ⟨3631954,3906680⟩,
  ⟨3631888,3906618⟩,
  ⟨3631822,3906557⟩,
  ⟨3631756,3906495⟩,
  ⟨3631690,3906434⟩,
  ⟨3631624,3906372⟩,
  ⟨3631558,3906311⟩,
  ⟨3631492,3906249⟩,
  ⟨3631426,3906188⟩,
  ⟨3631360,3906126⟩,
  ⟨3631294,3906065⟩,
  ⟨3631228,3906003⟩,
  ⟨3631162,3905942⟩,
  ⟨3631096,3905880⟩,
  ⟨3631030,3905819⟩,
  ⟨3630964,3905757⟩,
  ⟨3630898,3905696⟩
]

theorem screenA230300Block07840_07872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07840 screenA230300Boundary07872 screenA230300Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7840 screenA230300Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07872_07904 : List CellEndpoint := [
  ⟨3630832,3905634⟩,
  ⟨3630766,3905573⟩,
  ⟨3630700,3905512⟩,
  ⟨3630635,3905450⟩,
  ⟨3630569,3905389⟩,
  ⟨3630503,3905327⟩,
  ⟨3630437,3905266⟩,
  ⟨3630371,3905205⟩,
  ⟨3630305,3905143⟩,
  ⟨3630239,3905082⟩,
  ⟨3630174,3905020⟩,
  ⟨3630108,3904959⟩,
  ⟨3630042,3904898⟩,
  ⟨3629976,3904836⟩,
  ⟨3629910,3904775⟩,
  ⟨3629844,3904714⟩,
  ⟨3629779,3904652⟩,
  ⟨3629713,3904591⟩,
  ⟨3629647,3904530⟩,
  ⟨3629581,3904468⟩,
  ⟨3629515,3904407⟩,
  ⟨3629450,3904346⟩,
  ⟨3629384,3904285⟩,
  ⟨3629318,3904223⟩,
  ⟨3629252,3904162⟩,
  ⟨3629187,3904101⟩,
  ⟨3629121,3904040⟩,
  ⟨3629055,3903978⟩,
  ⟨3628990,3903917⟩,
  ⟨3628924,3903856⟩,
  ⟨3628858,3903795⟩,
  ⟨3628793,3903733⟩
]

theorem screenA230300Block07872_07904 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07872 screenA230300Boundary07904 screenA230300Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7872 screenA230300Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07904_07936 : List CellEndpoint := [
  ⟨3628727,3903672⟩,
  ⟨3628661,3903611⟩,
  ⟨3628595,3903550⟩,
  ⟨3628530,3903489⟩,
  ⟨3628464,3903427⟩,
  ⟨3628399,3903366⟩,
  ⟨3628333,3903305⟩,
  ⟨3628267,3903244⟩,
  ⟨3628202,3903183⟩,
  ⟨3628136,3903122⟩,
  ⟨3628070,3903060⟩,
  ⟨3628005,3902999⟩,
  ⟨3627939,3902938⟩,
  ⟨3627874,3902877⟩,
  ⟨3627808,3902816⟩,
  ⟨3627742,3902755⟩,
  ⟨3627677,3902694⟩,
  ⟨3627611,3902633⟩,
  ⟨3627546,3902571⟩,
  ⟨3627480,3902510⟩,
  ⟨3627415,3902449⟩,
  ⟨3627349,3902388⟩,
  ⟨3627284,3902327⟩,
  ⟨3627218,3902266⟩,
  ⟨3627153,3902205⟩,
  ⟨3627087,3902144⟩,
  ⟨3627022,3902083⟩,
  ⟨3626956,3902022⟩,
  ⟨3626891,3901961⟩,
  ⟨3626825,3901900⟩,
  ⟨3626760,3901839⟩,
  ⟨3626694,3901778⟩
]

theorem screenA230300Block07904_07936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07904 screenA230300Boundary07936 screenA230300Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7904 screenA230300Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07936_07968 : List CellEndpoint := [
  ⟨3626629,3901717⟩,
  ⟨3626563,3901656⟩,
  ⟨3626498,3901595⟩,
  ⟨3626432,3901534⟩,
  ⟨3626367,3901473⟩,
  ⟨3626301,3901412⟩,
  ⟨3626236,3901351⟩,
  ⟨3626171,3901290⟩,
  ⟨3626105,3901229⟩,
  ⟨3626040,3901168⟩,
  ⟨3625974,3901107⟩,
  ⟨3625909,3901046⟩,
  ⟨3625844,3900986⟩,
  ⟨3625778,3900925⟩,
  ⟨3625713,3900864⟩,
  ⟨3625648,3900803⟩,
  ⟨3625582,3900742⟩,
  ⟨3625517,3900681⟩,
  ⟨3625452,3900620⟩,
  ⟨3625386,3900559⟩,
  ⟨3625321,3900498⟩,
  ⟨3625256,3900438⟩,
  ⟨3625190,3900377⟩,
  ⟨3625125,3900316⟩,
  ⟨3625060,3900255⟩,
  ⟨3624994,3900194⟩,
  ⟨3624929,3900133⟩,
  ⟨3624864,3900073⟩,
  ⟨3624799,3900012⟩,
  ⟨3624733,3899951⟩,
  ⟨3624668,3899890⟩,
  ⟨3624603,3899829⟩
]

theorem screenA230300Block07936_07968 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07936 screenA230300Boundary07968 screenA230300Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7936 screenA230300Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07968_08000 : List CellEndpoint := [
  ⟨3624538,3899769⟩,
  ⟨3624472,3899708⟩,
  ⟨3624407,3899647⟩,
  ⟨3624342,3899586⟩,
  ⟨3624277,3899526⟩,
  ⟨3624212,3899465⟩,
  ⟨3624146,3899404⟩,
  ⟨3624081,3899343⟩,
  ⟨3624016,3899283⟩,
  ⟨3623951,3899222⟩,
  ⟨3623886,3899161⟩,
  ⟨3623820,3899101⟩,
  ⟨3623755,3899040⟩,
  ⟨3623690,3898979⟩,
  ⟨3623625,3898919⟩,
  ⟨3623560,3898858⟩,
  ⟨3623495,3898797⟩,
  ⟨3623430,3898737⟩,
  ⟨3623365,3898676⟩,
  ⟨3623299,3898615⟩,
  ⟨3623234,3898555⟩,
  ⟨3623169,3898494⟩,
  ⟨3623104,3898433⟩,
  ⟨3623039,3898373⟩,
  ⟨3622974,3898312⟩,
  ⟨3622909,3898251⟩,
  ⟨3622844,3898191⟩,
  ⟨3622779,3898130⟩,
  ⟨3622714,3898070⟩,
  ⟨3622649,3898009⟩,
  ⟨3622584,3897949⟩,
  ⟨3622519,3897888⟩
]

theorem screenA230300Block07968_08000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07968 screenA230300Boundary08000 screenA230300Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 7968 screenA230300Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08000_08032 : List CellEndpoint := [
  ⟨3622454,3897827⟩,
  ⟨3622389,3897767⟩,
  ⟨3622324,3897706⟩,
  ⟨3622259,3897646⟩,
  ⟨3622194,3897585⟩,
  ⟨3622129,3897525⟩,
  ⟨3622064,3897464⟩,
  ⟨3621999,3897404⟩,
  ⟨3621934,3897343⟩,
  ⟨3621869,3897283⟩,
  ⟨3621804,3897222⟩,
  ⟨3621739,3897162⟩,
  ⟨3621674,3897101⟩,
  ⟨3621609,3897041⟩,
  ⟨3621544,3896980⟩,
  ⟨3621479,3896920⟩,
  ⟨3621414,3896859⟩,
  ⟨3621349,3896799⟩,
  ⟨3621284,3896738⟩,
  ⟨3621220,3896678⟩,
  ⟨3621155,3896618⟩,
  ⟨3621090,3896557⟩,
  ⟨3621025,3896497⟩,
  ⟨3620960,3896436⟩,
  ⟨3620895,3896376⟩,
  ⟨3620830,3896316⟩,
  ⟨3620766,3896255⟩,
  ⟨3620701,3896195⟩,
  ⟨3620636,3896134⟩,
  ⟨3620571,3896074⟩,
  ⟨3620506,3896014⟩,
  ⟨3620441,3895953⟩
]

theorem screenA230300Block08000_08032 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08000 screenA230300Boundary08032 screenA230300Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8000 screenA230300Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08032_08064 : List CellEndpoint := [
  ⟨3620377,3895893⟩,
  ⟨3620312,3895833⟩,
  ⟨3620247,3895772⟩,
  ⟨3620182,3895712⟩,
  ⟨3620117,3895652⟩,
  ⟨3620053,3895591⟩,
  ⟨3619988,3895531⟩,
  ⟨3619923,3895471⟩,
  ⟨3619858,3895410⟩,
  ⟨3619794,3895350⟩,
  ⟨3619729,3895290⟩,
  ⟨3619664,3895230⟩,
  ⟨3619600,3895169⟩,
  ⟨3619535,3895109⟩,
  ⟨3619470,3895049⟩,
  ⟨3619405,3894989⟩,
  ⟨3619341,3894928⟩,
  ⟨3619276,3894868⟩,
  ⟨3619211,3894808⟩,
  ⟨3619147,3894748⟩,
  ⟨3619082,3894687⟩,
  ⟨3619017,3894627⟩,
  ⟨3618953,3894567⟩,
  ⟨3618888,3894507⟩,
  ⟨3618823,3894447⟩,
  ⟨3618759,3894386⟩,
  ⟨3618694,3894326⟩,
  ⟨3618630,3894266⟩,
  ⟨3618565,3894206⟩,
  ⟨3618500,3894146⟩,
  ⟨3618436,3894086⟩,
  ⟨3618371,3894026⟩
]

theorem screenA230300Block08032_08064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08032 screenA230300Boundary08064 screenA230300Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8032 screenA230300Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08064_08096 : List CellEndpoint := [
  ⟨3618307,3893965⟩,
  ⟨3618242,3893905⟩,
  ⟨3618177,3893845⟩,
  ⟨3618113,3893785⟩,
  ⟨3618048,3893725⟩,
  ⟨3617984,3893665⟩,
  ⟨3617919,3893605⟩,
  ⟨3617855,3893545⟩,
  ⟨3617790,3893485⟩,
  ⟨3617726,3893424⟩,
  ⟨3617661,3893364⟩,
  ⟨3617597,3893304⟩,
  ⟨3617532,3893244⟩,
  ⟨3617468,3893184⟩,
  ⟨3617403,3893124⟩,
  ⟨3617339,3893064⟩,
  ⟨3617274,3893004⟩,
  ⟨3617210,3892944⟩,
  ⟨3617145,3892884⟩,
  ⟨3617081,3892824⟩,
  ⟨3617016,3892764⟩,
  ⟨3616952,3892704⟩,
  ⟨3616888,3892644⟩,
  ⟨3616823,3892584⟩,
  ⟨3616759,3892524⟩,
  ⟨3616694,3892464⟩,
  ⟨3616630,3892404⟩,
  ⟨3616565,3892344⟩,
  ⟨3616501,3892284⟩,
  ⟨3616437,3892224⟩,
  ⟨3616372,3892164⟩,
  ⟨3616308,3892105⟩
]

theorem screenA230300Block08064_08096 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08064 screenA230300Boundary08096 screenA230300Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8064 screenA230300Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08096_08128 : List CellEndpoint := [
  ⟨3616244,3892045⟩,
  ⟨3616179,3891985⟩,
  ⟨3616115,3891925⟩,
  ⟨3616051,3891865⟩,
  ⟨3615986,3891805⟩,
  ⟨3615922,3891745⟩,
  ⟨3615858,3891685⟩,
  ⟨3615793,3891625⟩,
  ⟨3615729,3891565⟩,
  ⟨3615665,3891506⟩,
  ⟨3615600,3891446⟩,
  ⟨3615536,3891386⟩,
  ⟨3615472,3891326⟩,
  ⟨3615407,3891266⟩,
  ⟨3615343,3891206⟩,
  ⟨3615279,3891147⟩,
  ⟨3615215,3891087⟩,
  ⟨3615150,3891027⟩,
  ⟨3615086,3890967⟩,
  ⟨3615022,3890907⟩,
  ⟨3614958,3890848⟩,
  ⟨3614893,3890788⟩,
  ⟨3614829,3890728⟩,
  ⟨3614765,3890668⟩,
  ⟨3614701,3890608⟩,
  ⟨3614637,3890549⟩,
  ⟨3614572,3890489⟩,
  ⟨3614508,3890429⟩,
  ⟨3614444,3890369⟩,
  ⟨3614380,3890310⟩,
  ⟨3614316,3890250⟩,
  ⟨3614251,3890190⟩
]

theorem screenA230300Block08096_08128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08096 screenA230300Boundary08128 screenA230300Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8096 screenA230300Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08128_08160 : List CellEndpoint := [
  ⟨3614187,3890131⟩,
  ⟨3614123,3890071⟩,
  ⟨3614059,3890011⟩,
  ⟨3613995,3889951⟩,
  ⟨3613931,3889892⟩,
  ⟨3613867,3889832⟩,
  ⟨3613803,3889772⟩,
  ⟨3613738,3889713⟩,
  ⟨3613674,3889653⟩,
  ⟨3613610,3889593⟩,
  ⟨3613546,3889534⟩,
  ⟨3613482,3889474⟩,
  ⟨3613418,3889414⟩,
  ⟨3613354,3889355⟩,
  ⟨3613290,3889295⟩,
  ⟨3613226,3889236⟩,
  ⟨3613162,3889176⟩,
  ⟨3613098,3889116⟩,
  ⟨3613034,3889057⟩,
  ⟨3612970,3888997⟩,
  ⟨3612906,3888938⟩,
  ⟨3612842,3888878⟩,
  ⟨3612778,3888818⟩,
  ⟨3612714,3888759⟩,
  ⟨3612650,3888699⟩,
  ⟨3612586,3888640⟩,
  ⟨3612522,3888580⟩,
  ⟨3612458,3888521⟩,
  ⟨3612394,3888461⟩,
  ⟨3612330,3888402⟩,
  ⟨3612266,3888342⟩,
  ⟨3612202,3888283⟩
]

theorem screenA230300Block08128_08160 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08128 screenA230300Boundary08160 screenA230300Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8128 screenA230300Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows08160_08192 : List CellEndpoint := [
  ⟨3612138,3888223⟩,
  ⟨3612074,3888164⟩,
  ⟨3612010,3888104⟩,
  ⟨3611946,3888045⟩,
  ⟨3611882,3887985⟩,
  ⟨3611818,3887926⟩,
  ⟨3611754,3887866⟩,
  ⟨3611690,3887807⟩,
  ⟨3611627,3887747⟩,
  ⟨3611563,3887688⟩,
  ⟨3611499,3887628⟩,
  ⟨3611435,3887569⟩,
  ⟨3611371,3887510⟩,
  ⟨3611307,3887450⟩,
  ⟨3611243,3887391⟩,
  ⟨3611179,3887331⟩,
  ⟨3611116,3887272⟩,
  ⟨3611052,3887213⟩,
  ⟨3610988,3887153⟩,
  ⟨3610924,3887094⟩,
  ⟨3610860,3887034⟩,
  ⟨3610797,3886975⟩,
  ⟨3610733,3886916⟩,
  ⟨3610669,3886856⟩,
  ⟨3610605,3886797⟩,
  ⟨3610541,3886738⟩,
  ⟨3610478,3886678⟩,
  ⟨3610414,3886619⟩,
  ⟨3610350,3886560⟩,
  ⟨3610286,3886500⟩,
  ⟨3610223,3886441⟩,
  ⟨3610159,3886382⟩
]

theorem screenA230300Block08160_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08160 screenA230300Boundary08192 screenA230300Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 8160 screenA230300Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows07680_07744 : List CellEndpoint := screenA230300Rows07680_07712++screenA230300Rows07712_07744
theorem screenA230300Block07680_07744 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07680 screenA230300Boundary07744 screenA230300Rows07680_07744 :=
  screenA230300Block07680_07712.append screenA230300Block07712_07744

def screenA230300Rows07744_07808 : List CellEndpoint := screenA230300Rows07744_07776++screenA230300Rows07776_07808
theorem screenA230300Block07744_07808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07744 screenA230300Boundary07808 screenA230300Rows07744_07808 :=
  screenA230300Block07744_07776.append screenA230300Block07776_07808

def screenA230300Rows07680_07808 : List CellEndpoint := screenA230300Rows07680_07744++screenA230300Rows07744_07808
theorem screenA230300Block07680_07808 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07680 screenA230300Boundary07808 screenA230300Rows07680_07808 :=
  screenA230300Block07680_07744.append screenA230300Block07744_07808

def screenA230300Rows07808_07872 : List CellEndpoint := screenA230300Rows07808_07840++screenA230300Rows07840_07872
theorem screenA230300Block07808_07872 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07808 screenA230300Boundary07872 screenA230300Rows07808_07872 :=
  screenA230300Block07808_07840.append screenA230300Block07840_07872

def screenA230300Rows07872_07936 : List CellEndpoint := screenA230300Rows07872_07904++screenA230300Rows07904_07936
theorem screenA230300Block07872_07936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07872 screenA230300Boundary07936 screenA230300Rows07872_07936 :=
  screenA230300Block07872_07904.append screenA230300Block07904_07936

def screenA230300Rows07808_07936 : List CellEndpoint := screenA230300Rows07808_07872++screenA230300Rows07872_07936
theorem screenA230300Block07808_07936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07808 screenA230300Boundary07936 screenA230300Rows07808_07936 :=
  screenA230300Block07808_07872.append screenA230300Block07872_07936

def screenA230300Rows07680_07936 : List CellEndpoint := screenA230300Rows07680_07808++screenA230300Rows07808_07936
theorem screenA230300Block07680_07936 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07680 screenA230300Boundary07936 screenA230300Rows07680_07936 :=
  screenA230300Block07680_07808.append screenA230300Block07808_07936

def screenA230300Rows07936_08000 : List CellEndpoint := screenA230300Rows07936_07968++screenA230300Rows07968_08000
theorem screenA230300Block07936_08000 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07936 screenA230300Boundary08000 screenA230300Rows07936_08000 :=
  screenA230300Block07936_07968.append screenA230300Block07968_08000

def screenA230300Rows08000_08064 : List CellEndpoint := screenA230300Rows08000_08032++screenA230300Rows08032_08064
theorem screenA230300Block08000_08064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08000 screenA230300Boundary08064 screenA230300Rows08000_08064 :=
  screenA230300Block08000_08032.append screenA230300Block08032_08064

def screenA230300Rows07936_08064 : List CellEndpoint := screenA230300Rows07936_08000++screenA230300Rows08000_08064
theorem screenA230300Block07936_08064 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07936 screenA230300Boundary08064 screenA230300Rows07936_08064 :=
  screenA230300Block07936_08000.append screenA230300Block08000_08064

def screenA230300Rows08064_08128 : List CellEndpoint := screenA230300Rows08064_08096++screenA230300Rows08096_08128
theorem screenA230300Block08064_08128 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08064 screenA230300Boundary08128 screenA230300Rows08064_08128 :=
  screenA230300Block08064_08096.append screenA230300Block08096_08128

def screenA230300Rows08128_08192 : List CellEndpoint := screenA230300Rows08128_08160++screenA230300Rows08160_08192
theorem screenA230300Block08128_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08128 screenA230300Boundary08192 screenA230300Rows08128_08192 :=
  screenA230300Block08128_08160.append screenA230300Block08160_08192

def screenA230300Rows08064_08192 : List CellEndpoint := screenA230300Rows08064_08128++screenA230300Rows08128_08192
theorem screenA230300Block08064_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary08064 screenA230300Boundary08192 screenA230300Rows08064_08192 :=
  screenA230300Block08064_08128.append screenA230300Block08128_08192

def screenA230300Rows07936_08192 : List CellEndpoint := screenA230300Rows07936_08064++screenA230300Rows08064_08192
theorem screenA230300Block07936_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07936 screenA230300Boundary08192 screenA230300Rows07936_08192 :=
  screenA230300Block07936_08064.append screenA230300Block08064_08192

def screenA230300Rows07680_08192 : List CellEndpoint := screenA230300Rows07680_07936++screenA230300Rows07936_08192
theorem screenA230300Block07680_08192 : GridCertificateBlock screenA230300Parameters screenA230300Boundary07680 screenA230300Boundary08192 screenA230300Rows07680_08192 :=
  screenA230300Block07680_07936.append screenA230300Block07936_08192

end V8.RealModel.ScreenGrid
