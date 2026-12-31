import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows12288_12320 : List CellEndpoint := [
  ⟨3635080,3912919⟩,
  ⟨3635037,3912880⟩,
  ⟨3634994,3912841⟩,
  ⟨3634951,3912801⟩,
  ⟨3634907,3912762⟩,
  ⟨3634864,3912723⟩,
  ⟨3634821,3912683⟩,
  ⟨3634778,3912644⟩,
  ⟨3634734,3912605⟩,
  ⟨3634691,3912566⟩,
  ⟨3634648,3912526⟩,
  ⟨3634605,3912487⟩,
  ⟨3634561,3912448⟩,
  ⟨3634518,3912409⟩,
  ⟨3634475,3912369⟩,
  ⟨3634432,3912330⟩,
  ⟨3634389,3912291⟩,
  ⟨3634345,3912252⟩,
  ⟨3634302,3912212⟩,
  ⟨3634259,3912173⟩,
  ⟨3634216,3912134⟩,
  ⟨3634173,3912095⟩,
  ⟨3634129,3912056⟩,
  ⟨3634086,3912016⟩,
  ⟨3634043,3911977⟩,
  ⟨3634000,3911938⟩,
  ⟨3633957,3911899⟩,
  ⟨3633913,3911859⟩,
  ⟨3633870,3911820⟩,
  ⟨3633827,3911781⟩,
  ⟨3633784,3911742⟩,
  ⟨3633741,3911703⟩
]

theorem screenB546400Block12288_12320 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary12320 screenB546400Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12288 screenB546400Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12320_12352 : List CellEndpoint := [
  ⟨3633698,3911663⟩,
  ⟨3633654,3911624⟩,
  ⟨3633611,3911585⟩,
  ⟨3633568,3911546⟩,
  ⟨3633525,3911507⟩,
  ⟨3633482,3911467⟩,
  ⟨3633439,3911428⟩,
  ⟨3633395,3911389⟩,
  ⟨3633352,3911350⟩,
  ⟨3633309,3911311⟩,
  ⟨3633266,3911272⟩,
  ⟨3633223,3911232⟩,
  ⟨3633180,3911193⟩,
  ⟨3633137,3911154⟩,
  ⟨3633094,3911115⟩,
  ⟨3633050,3911076⟩,
  ⟨3633007,3911037⟩,
  ⟨3632964,3910997⟩,
  ⟨3632921,3910958⟩,
  ⟨3632878,3910919⟩,
  ⟨3632835,3910880⟩,
  ⟨3632792,3910841⟩,
  ⟨3632749,3910802⟩,
  ⟨3632706,3910763⟩,
  ⟨3632662,3910723⟩,
  ⟨3632619,3910684⟩,
  ⟨3632576,3910645⟩,
  ⟨3632533,3910606⟩,
  ⟨3632490,3910567⟩,
  ⟨3632447,3910528⟩,
  ⟨3632404,3910489⟩,
  ⟨3632361,3910450⟩
]

theorem screenB546400Block12320_12352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12320 screenB546400Boundary12352 screenB546400Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12320 screenB546400Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12352_12384 : List CellEndpoint := [
  ⟨3632318,3910410⟩,
  ⟨3632275,3910371⟩,
  ⟨3632232,3910332⟩,
  ⟨3632189,3910293⟩,
  ⟨3632145,3910254⟩,
  ⟨3632102,3910215⟩,
  ⟨3632059,3910176⟩,
  ⟨3632016,3910137⟩,
  ⟨3631973,3910098⟩,
  ⟨3631930,3910059⟩,
  ⟨3631887,3910020⟩,
  ⟨3631844,3909980⟩,
  ⟨3631801,3909941⟩,
  ⟨3631758,3909902⟩,
  ⟨3631715,3909863⟩,
  ⟨3631672,3909824⟩,
  ⟨3631629,3909785⟩,
  ⟨3631586,3909746⟩,
  ⟨3631543,3909707⟩,
  ⟨3631500,3909668⟩,
  ⟨3631457,3909629⟩,
  ⟨3631414,3909590⟩,
  ⟨3631371,3909551⟩,
  ⟨3631328,3909512⟩,
  ⟨3631285,3909473⟩,
  ⟨3631242,3909434⟩,
  ⟨3631199,3909395⟩,
  ⟨3631156,3909356⟩,
  ⟨3631113,3909317⟩,
  ⟨3631070,3909278⟩,
  ⟨3631027,3909239⟩,
  ⟨3630984,3909199⟩
]

theorem screenB546400Block12352_12384 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12352 screenB546400Boundary12384 screenB546400Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12352 screenB546400Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12384_12416 : List CellEndpoint := [
  ⟨3630941,3909160⟩,
  ⟨3630898,3909121⟩,
  ⟨3630855,3909082⟩,
  ⟨3630812,3909043⟩,
  ⟨3630769,3909004⟩,
  ⟨3630726,3908965⟩,
  ⟨3630683,3908926⟩,
  ⟨3630640,3908887⟩,
  ⟨3630597,3908848⟩,
  ⟨3630554,3908809⟩,
  ⟨3630511,3908770⟩,
  ⟨3630468,3908731⟩,
  ⟨3630425,3908692⟩,
  ⟨3630382,3908653⟩,
  ⟨3630339,3908615⟩,
  ⟨3630296,3908576⟩,
  ⟨3630253,3908537⟩,
  ⟨3630210,3908498⟩,
  ⟨3630167,3908459⟩,
  ⟨3630124,3908420⟩,
  ⟨3630081,3908381⟩,
  ⟨3630038,3908342⟩,
  ⟨3629995,3908303⟩,
  ⟨3629953,3908264⟩,
  ⟨3629910,3908225⟩,
  ⟨3629867,3908186⟩,
  ⟨3629824,3908147⟩,
  ⟨3629781,3908108⟩,
  ⟨3629738,3908069⟩,
  ⟨3629695,3908030⟩,
  ⟨3629652,3907991⟩,
  ⟨3629609,3907952⟩
]

theorem screenB546400Block12384_12416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12384 screenB546400Boundary12416 screenB546400Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12384 screenB546400Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12416_12448 : List CellEndpoint := [
  ⟨3629566,3907913⟩,
  ⟨3629523,3907874⟩,
  ⟨3629480,3907835⟩,
  ⟨3629438,3907797⟩,
  ⟨3629395,3907758⟩,
  ⟨3629352,3907719⟩,
  ⟨3629309,3907680⟩,
  ⟨3629266,3907641⟩,
  ⟨3629223,3907602⟩,
  ⟨3629180,3907563⟩,
  ⟨3629137,3907524⟩,
  ⟨3629095,3907485⟩,
  ⟨3629052,3907446⟩,
  ⟨3629009,3907407⟩,
  ⟨3628966,3907369⟩,
  ⟨3628923,3907330⟩,
  ⟨3628880,3907291⟩,
  ⟨3628837,3907252⟩,
  ⟨3628794,3907213⟩,
  ⟨3628752,3907174⟩,
  ⟨3628709,3907135⟩,
  ⟨3628666,3907096⟩,
  ⟨3628623,3907058⟩,
  ⟨3628580,3907019⟩,
  ⟨3628537,3906980⟩,
  ⟨3628495,3906941⟩,
  ⟨3628452,3906902⟩,
  ⟨3628409,3906863⟩,
  ⟨3628366,3906824⟩,
  ⟨3628323,3906786⟩,
  ⟨3628280,3906747⟩,
  ⟨3628238,3906708⟩
]

theorem screenB546400Block12416_12448 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12416 screenB546400Boundary12448 screenB546400Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12416 screenB546400Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12448_12480 : List CellEndpoint := [
  ⟨3628195,3906669⟩,
  ⟨3628152,3906630⟩,
  ⟨3628109,3906591⟩,
  ⟨3628066,3906553⟩,
  ⟨3628023,3906514⟩,
  ⟨3627981,3906475⟩,
  ⟨3627938,3906436⟩,
  ⟨3627895,3906397⟩,
  ⟨3627852,3906358⟩,
  ⟨3627809,3906320⟩,
  ⟨3627767,3906281⟩,
  ⟨3627724,3906242⟩,
  ⟨3627681,3906203⟩,
  ⟨3627638,3906164⟩,
  ⟨3627596,3906126⟩,
  ⟨3627553,3906087⟩,
  ⟨3627510,3906048⟩,
  ⟨3627467,3906009⟩,
  ⟨3627424,3905970⟩,
  ⟨3627382,3905932⟩,
  ⟨3627339,3905893⟩,
  ⟨3627296,3905854⟩,
  ⟨3627253,3905815⟩,
  ⟨3627211,3905776⟩,
  ⟨3627168,3905738⟩,
  ⟨3627125,3905699⟩,
  ⟨3627082,3905660⟩,
  ⟨3627040,3905621⟩,
  ⟨3626997,3905583⟩,
  ⟨3626954,3905544⟩,
  ⟨3626912,3905505⟩,
  ⟨3626869,3905466⟩
]

theorem screenB546400Block12448_12480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12448 screenB546400Boundary12480 screenB546400Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12448 screenB546400Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12480_12512 : List CellEndpoint := [
  ⟨3626826,3905428⟩,
  ⟨3626783,3905389⟩,
  ⟨3626741,3905350⟩,
  ⟨3626698,3905311⟩,
  ⟨3626655,3905273⟩,
  ⟨3626612,3905234⟩,
  ⟨3626570,3905195⟩,
  ⟨3626527,3905156⟩,
  ⟨3626484,3905118⟩,
  ⟨3626442,3905079⟩,
  ⟨3626399,3905040⟩,
  ⟨3626356,3905001⟩,
  ⟨3626314,3904963⟩,
  ⟨3626271,3904924⟩,
  ⟨3626228,3904885⟩,
  ⟨3626185,3904847⟩,
  ⟨3626143,3904808⟩,
  ⟨3626100,3904769⟩,
  ⟨3626057,3904731⟩,
  ⟨3626015,3904692⟩,
  ⟨3625972,3904653⟩,
  ⟨3625929,3904614⟩,
  ⟨3625887,3904576⟩,
  ⟨3625844,3904537⟩,
  ⟨3625801,3904498⟩,
  ⟨3625759,3904460⟩,
  ⟨3625716,3904421⟩,
  ⟨3625673,3904382⟩,
  ⟨3625631,3904344⟩,
  ⟨3625588,3904305⟩,
  ⟨3625545,3904266⟩,
  ⟨3625503,3904228⟩
]

theorem screenB546400Block12480_12512 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12480 screenB546400Boundary12512 screenB546400Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12480 screenB546400Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12512_12544 : List CellEndpoint := [
  ⟨3625460,3904189⟩,
  ⟨3625417,3904150⟩,
  ⟨3625375,3904112⟩,
  ⟨3625332,3904073⟩,
  ⟨3625290,3904034⟩,
  ⟨3625247,3903996⟩,
  ⟨3625204,3903957⟩,
  ⟨3625162,3903918⟩,
  ⟨3625119,3903880⟩,
  ⟨3625076,3903841⟩,
  ⟨3625034,3903802⟩,
  ⟨3624991,3903764⟩,
  ⟨3624949,3903725⟩,
  ⟨3624906,3903687⟩,
  ⟨3624863,3903648⟩,
  ⟨3624821,3903609⟩,
  ⟨3624778,3903571⟩,
  ⟨3624736,3903532⟩,
  ⟨3624693,3903493⟩,
  ⟨3624650,3903455⟩,
  ⟨3624608,3903416⟩,
  ⟨3624565,3903378⟩,
  ⟨3624523,3903339⟩,
  ⟨3624480,3903300⟩,
  ⟨3624437,3903262⟩,
  ⟨3624395,3903223⟩,
  ⟨3624352,3903185⟩,
  ⟨3624310,3903146⟩,
  ⟨3624267,3903107⟩,
  ⟨3624225,3903069⟩,
  ⟨3624182,3903030⟩,
  ⟨3624140,3902992⟩
]

theorem screenB546400Block12512_12544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12512 screenB546400Boundary12544 screenB546400Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12512 screenB546400Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12544_12576 : List CellEndpoint := [
  ⟨3624097,3902953⟩,
  ⟨3624054,3902915⟩,
  ⟨3624012,3902876⟩,
  ⟨3623969,3902837⟩,
  ⟨3623927,3902799⟩,
  ⟨3623884,3902760⟩,
  ⟨3623842,3902722⟩,
  ⟨3623799,3902683⟩,
  ⟨3623757,3902645⟩,
  ⟨3623714,3902606⟩,
  ⟨3623672,3902568⟩,
  ⟨3623629,3902529⟩,
  ⟨3623586,3902490⟩,
  ⟨3623544,3902452⟩,
  ⟨3623501,3902413⟩,
  ⟨3623459,3902375⟩,
  ⟨3623416,3902336⟩,
  ⟨3623374,3902298⟩,
  ⟨3623331,3902259⟩,
  ⟨3623289,3902221⟩,
  ⟨3623246,3902182⟩,
  ⟨3623204,3902144⟩,
  ⟨3623161,3902105⟩,
  ⟨3623119,3902067⟩,
  ⟨3623076,3902028⟩,
  ⟨3623034,3901990⟩,
  ⟨3622991,3901951⟩,
  ⟨3622949,3901913⟩,
  ⟨3622906,3901874⟩,
  ⟨3622864,3901836⟩,
  ⟨3622821,3901797⟩,
  ⟨3622779,3901759⟩
]

theorem screenB546400Block12544_12576 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12544 screenB546400Boundary12576 screenB546400Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12544 screenB546400Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12576_12608 : List CellEndpoint := [
  ⟨3622736,3901720⟩,
  ⟨3622694,3901682⟩,
  ⟨3622652,3901643⟩,
  ⟨3622609,3901605⟩,
  ⟨3622567,3901566⟩,
  ⟨3622524,3901528⟩,
  ⟨3622482,3901489⟩,
  ⟨3622439,3901451⟩,
  ⟨3622397,3901412⟩,
  ⟨3622354,3901374⟩,
  ⟨3622312,3901335⟩,
  ⟨3622269,3901297⟩,
  ⟨3622227,3901258⟩,
  ⟨3622185,3901220⟩,
  ⟨3622142,3901182⟩,
  ⟨3622100,3901143⟩,
  ⟨3622057,3901105⟩,
  ⟨3622015,3901066⟩,
  ⟨3621972,3901028⟩,
  ⟨3621930,3900989⟩,
  ⟨3621888,3900951⟩,
  ⟨3621845,3900912⟩,
  ⟨3621803,3900874⟩,
  ⟨3621760,3900836⟩,
  ⟨3621718,3900797⟩,
  ⟨3621676,3900759⟩,
  ⟨3621633,3900720⟩,
  ⟨3621591,3900682⟩,
  ⟨3621548,3900644⟩,
  ⟨3621506,3900605⟩,
  ⟨3621464,3900567⟩,
  ⟨3621421,3900528⟩
]

theorem screenB546400Block12576_12608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12576 screenB546400Boundary12608 screenB546400Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12576 screenB546400Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12608_12640 : List CellEndpoint := [
  ⟨3621379,3900490⟩,
  ⟨3621336,3900452⟩,
  ⟨3621294,3900413⟩,
  ⟨3621252,3900375⟩,
  ⟨3621209,3900336⟩,
  ⟨3621167,3900298⟩,
  ⟨3621124,3900260⟩,
  ⟨3621082,3900221⟩,
  ⟨3621040,3900183⟩,
  ⟨3620997,3900144⟩,
  ⟨3620955,3900106⟩,
  ⟨3620913,3900068⟩,
  ⟨3620870,3900029⟩,
  ⟨3620828,3899991⟩,
  ⟨3620786,3899953⟩,
  ⟨3620743,3899914⟩,
  ⟨3620701,3899876⟩,
  ⟨3620659,3899837⟩,
  ⟨3620616,3899799⟩,
  ⟨3620574,3899761⟩,
  ⟨3620531,3899722⟩,
  ⟨3620489,3899684⟩,
  ⟨3620447,3899646⟩,
  ⟨3620405,3899607⟩,
  ⟨3620362,3899569⟩,
  ⟨3620320,3899531⟩,
  ⟨3620278,3899492⟩,
  ⟨3620235,3899454⟩,
  ⟨3620193,3899416⟩,
  ⟨3620151,3899377⟩,
  ⟨3620108,3899339⟩,
  ⟨3620066,3899301⟩
]

theorem screenB546400Block12608_12640 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12608 screenB546400Boundary12640 screenB546400Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12608 screenB546400Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12640_12672 : List CellEndpoint := [
  ⟨3620024,3899262⟩,
  ⟨3619981,3899224⟩,
  ⟨3619939,3899186⟩,
  ⟨3619897,3899148⟩,
  ⟨3619854,3899109⟩,
  ⟨3619812,3899071⟩,
  ⟨3619770,3899033⟩,
  ⟨3619728,3898994⟩,
  ⟨3619685,3898956⟩,
  ⟨3619643,3898918⟩,
  ⟨3619601,3898879⟩,
  ⟨3619559,3898841⟩,
  ⟨3619516,3898803⟩,
  ⟨3619474,3898765⟩,
  ⟨3619432,3898726⟩,
  ⟨3619389,3898688⟩,
  ⟨3619347,3898650⟩,
  ⟨3619305,3898611⟩,
  ⟨3619263,3898573⟩,
  ⟨3619220,3898535⟩,
  ⟨3619178,3898497⟩,
  ⟨3619136,3898458⟩,
  ⟨3619094,3898420⟩,
  ⟨3619051,3898382⟩,
  ⟨3619009,3898344⟩,
  ⟨3618967,3898305⟩,
  ⟨3618925,3898267⟩,
  ⟨3618883,3898229⟩,
  ⟨3618840,3898191⟩,
  ⟨3618798,3898152⟩,
  ⟨3618756,3898114⟩,
  ⟨3618714,3898076⟩
]

theorem screenB546400Block12640_12672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12640 screenB546400Boundary12672 screenB546400Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12640 screenB546400Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12672_12704 : List CellEndpoint := [
  ⟨3618671,3898038⟩,
  ⟨3618629,3898000⟩,
  ⟨3618587,3897961⟩,
  ⟨3618545,3897923⟩,
  ⟨3618503,3897885⟩,
  ⟨3618460,3897847⟩,
  ⟨3618418,3897808⟩,
  ⟨3618376,3897770⟩,
  ⟨3618334,3897732⟩,
  ⟨3618292,3897694⟩,
  ⟨3618249,3897656⟩,
  ⟨3618207,3897617⟩,
  ⟨3618165,3897579⟩,
  ⟨3618123,3897541⟩,
  ⟨3618081,3897503⟩,
  ⟨3618039,3897465⟩,
  ⟨3617996,3897426⟩,
  ⟨3617954,3897388⟩,
  ⟨3617912,3897350⟩,
  ⟨3617870,3897312⟩,
  ⟨3617828,3897274⟩,
  ⟨3617786,3897236⟩,
  ⟨3617743,3897197⟩,
  ⟨3617701,3897159⟩,
  ⟨3617659,3897121⟩,
  ⟨3617617,3897083⟩,
  ⟨3617575,3897045⟩,
  ⟨3617533,3897007⟩,
  ⟨3617490,3896968⟩,
  ⟨3617448,3896930⟩,
  ⟨3617406,3896892⟩,
  ⟨3617364,3896854⟩
]

theorem screenB546400Block12672_12704 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12672 screenB546400Boundary12704 screenB546400Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12672 screenB546400Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12704_12736 : List CellEndpoint := [
  ⟨3617322,3896816⟩,
  ⟨3617280,3896778⟩,
  ⟨3617238,3896740⟩,
  ⟨3617196,3896701⟩,
  ⟨3617153,3896663⟩,
  ⟨3617111,3896625⟩,
  ⟨3617069,3896587⟩,
  ⟨3617027,3896549⟩,
  ⟨3616985,3896511⟩,
  ⟨3616943,3896473⟩,
  ⟨3616901,3896434⟩,
  ⟨3616859,3896396⟩,
  ⟨3616816,3896358⟩,
  ⟨3616774,3896320⟩,
  ⟨3616732,3896282⟩,
  ⟨3616690,3896244⟩,
  ⟨3616648,3896206⟩,
  ⟨3616606,3896168⟩,
  ⟨3616564,3896130⟩,
  ⟨3616522,3896092⟩,
  ⟨3616480,3896053⟩,
  ⟨3616438,3896015⟩,
  ⟨3616396,3895977⟩,
  ⟨3616353,3895939⟩,
  ⟨3616311,3895901⟩,
  ⟨3616269,3895863⟩,
  ⟨3616227,3895825⟩,
  ⟨3616185,3895787⟩,
  ⟨3616143,3895749⟩,
  ⟨3616101,3895711⟩,
  ⟨3616059,3895673⟩,
  ⟨3616017,3895635⟩
]

theorem screenB546400Block12704_12736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12704 screenB546400Boundary12736 screenB546400Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12704 screenB546400Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12736_12768 : List CellEndpoint := [
  ⟨3615975,3895597⟩,
  ⟨3615933,3895559⟩,
  ⟨3615891,3895520⟩,
  ⟨3615849,3895482⟩,
  ⟨3615807,3895444⟩,
  ⟨3615765,3895406⟩,
  ⟨3615723,3895368⟩,
  ⟨3615681,3895330⟩,
  ⟨3615639,3895292⟩,
  ⟨3615596,3895254⟩,
  ⟨3615554,3895216⟩,
  ⟨3615512,3895178⟩,
  ⟨3615470,3895140⟩,
  ⟨3615428,3895102⟩,
  ⟨3615386,3895064⟩,
  ⟨3615344,3895026⟩,
  ⟨3615302,3894988⟩,
  ⟨3615260,3894950⟩,
  ⟨3615218,3894912⟩,
  ⟨3615176,3894874⟩,
  ⟨3615134,3894836⟩,
  ⟨3615092,3894798⟩,
  ⟨3615050,3894760⟩,
  ⟨3615008,3894722⟩,
  ⟨3614966,3894684⟩,
  ⟨3614924,3894646⟩,
  ⟨3614882,3894608⟩,
  ⟨3614840,3894570⟩,
  ⟨3614798,3894532⟩,
  ⟨3614756,3894494⟩,
  ⟨3614714,3894456⟩,
  ⟨3614672,3894418⟩
]

theorem screenB546400Block12736_12768 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12736 screenB546400Boundary12768 screenB546400Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12736 screenB546400Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12768_12800 : List CellEndpoint := [
  ⟨3614631,3894380⟩,
  ⟨3614589,3894342⟩,
  ⟨3614547,3894304⟩,
  ⟨3614505,3894266⟩,
  ⟨3614463,3894228⟩,
  ⟨3614421,3894190⟩,
  ⟨3614379,3894152⟩,
  ⟨3614337,3894114⟩,
  ⟨3614295,3894076⟩,
  ⟨3614253,3894038⟩,
  ⟨3614211,3894000⟩,
  ⟨3614169,3893963⟩,
  ⟨3614127,3893925⟩,
  ⟨3614085,3893887⟩,
  ⟨3614043,3893849⟩,
  ⟨3614001,3893811⟩,
  ⟨3613959,3893773⟩,
  ⟨3613917,3893735⟩,
  ⟨3613876,3893697⟩,
  ⟨3613834,3893659⟩,
  ⟨3613792,3893621⟩,
  ⟨3613750,3893583⟩,
  ⟨3613708,3893545⟩,
  ⟨3613666,3893507⟩,
  ⟨3613624,3893469⟩,
  ⟨3613582,3893432⟩,
  ⟨3613540,3893394⟩,
  ⟨3613498,3893356⟩,
  ⟨3613456,3893318⟩,
  ⟨3613415,3893280⟩,
  ⟨3613373,3893242⟩,
  ⟨3613331,3893204⟩
]

theorem screenB546400Block12768_12800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12768 screenB546400Boundary12800 screenB546400Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12768 screenB546400Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12800_12832 : List CellEndpoint := [
  ⟨3613289,3893166⟩,
  ⟨3613247,3893128⟩,
  ⟨3613205,3893090⟩,
  ⟨3613163,3893053⟩,
  ⟨3613121,3893015⟩,
  ⟨3613080,3892977⟩,
  ⟨3613038,3892939⟩,
  ⟨3612996,3892901⟩,
  ⟨3612954,3892863⟩,
  ⟨3612912,3892825⟩,
  ⟨3612870,3892787⟩,
  ⟨3612828,3892750⟩,
  ⟨3612787,3892712⟩,
  ⟨3612745,3892674⟩,
  ⟨3612703,3892636⟩,
  ⟨3612661,3892598⟩,
  ⟨3612619,3892560⟩,
  ⟨3612577,3892523⟩,
  ⟨3612536,3892485⟩,
  ⟨3612494,3892447⟩,
  ⟨3612452,3892409⟩,
  ⟨3612410,3892371⟩,
  ⟨3612368,3892333⟩,
  ⟨3612326,3892295⟩,
  ⟨3612285,3892258⟩,
  ⟨3612243,3892220⟩,
  ⟨3612201,3892182⟩,
  ⟨3612159,3892144⟩,
  ⟨3612117,3892106⟩,
  ⟨3612076,3892069⟩,
  ⟨3612034,3892031⟩,
  ⟨3611992,3891993⟩
]

theorem screenB546400Block12800_12832 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12800 screenB546400Boundary12832 screenB546400Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12800 screenB546400Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12832_12864 : List CellEndpoint := [
  ⟨3611950,3891955⟩,
  ⟨3611908,3891917⟩,
  ⟨3611867,3891880⟩,
  ⟨3611825,3891842⟩,
  ⟨3611783,3891804⟩,
  ⟨3611741,3891766⟩,
  ⟨3611699,3891728⟩,
  ⟨3611658,3891691⟩,
  ⟨3611616,3891653⟩,
  ⟨3611574,3891615⟩,
  ⟨3611532,3891577⟩,
  ⟨3611491,3891539⟩,
  ⟨3611449,3891502⟩,
  ⟨3611407,3891464⟩,
  ⟨3611365,3891426⟩,
  ⟨3611323,3891388⟩,
  ⟨3611282,3891351⟩,
  ⟨3611240,3891313⟩,
  ⟨3611198,3891275⟩,
  ⟨3611156,3891237⟩,
  ⟨3611115,3891200⟩,
  ⟨3611073,3891162⟩,
  ⟨3611031,3891124⟩,
  ⟨3610989,3891086⟩,
  ⟨3610948,3891049⟩,
  ⟨3610906,3891011⟩,
  ⟨3610864,3890973⟩,
  ⟨3610822,3890935⟩,
  ⟨3610781,3890898⟩,
  ⟨3610739,3890860⟩,
  ⟨3610697,3890822⟩,
  ⟨3610655,3890784⟩
]

theorem screenB546400Block12832_12864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12832 screenB546400Boundary12864 screenB546400Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12832 screenB546400Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12864_12896 : List CellEndpoint := [
  ⟨3610614,3890747⟩,
  ⟨3610572,3890709⟩,
  ⟨3610530,3890671⟩,
  ⟨3610489,3890634⟩,
  ⟨3610447,3890596⟩,
  ⟨3610405,3890558⟩,
  ⟨3610363,3890520⟩,
  ⟨3610322,3890483⟩,
  ⟨3610280,3890445⟩,
  ⟨3610238,3890407⟩,
  ⟨3610197,3890370⟩,
  ⟨3610155,3890332⟩,
  ⟨3610113,3890294⟩,
  ⟨3610072,3890257⟩,
  ⟨3610030,3890219⟩,
  ⟨3609988,3890181⟩,
  ⟨3609946,3890143⟩,
  ⟨3609905,3890106⟩,
  ⟨3609863,3890068⟩,
  ⟨3609821,3890030⟩,
  ⟨3609780,3889993⟩,
  ⟨3609738,3889955⟩,
  ⟨3609696,3889917⟩,
  ⟨3609655,3889880⟩,
  ⟨3609613,3889842⟩,
  ⟨3609571,3889804⟩,
  ⟨3609530,3889767⟩,
  ⟨3609488,3889729⟩,
  ⟨3609446,3889692⟩,
  ⟨3609405,3889654⟩,
  ⟨3609363,3889616⟩,
  ⟨3609321,3889579⟩
]

theorem screenB546400Block12864_12896 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12864 screenB546400Boundary12896 screenB546400Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12864 screenB546400Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12896_12928 : List CellEndpoint := [
  ⟨3609280,3889541⟩,
  ⟨3609238,3889503⟩,
  ⟨3609197,3889466⟩,
  ⟨3609155,3889428⟩,
  ⟨3609113,3889390⟩,
  ⟨3609072,3889353⟩,
  ⟨3609030,3889315⟩,
  ⟨3608988,3889278⟩,
  ⟨3608947,3889240⟩,
  ⟨3608905,3889202⟩,
  ⟨3608864,3889165⟩,
  ⟨3608822,3889127⟩,
  ⟨3608780,3889089⟩,
  ⟨3608739,3889052⟩,
  ⟨3608697,3889014⟩,
  ⟨3608656,3888977⟩,
  ⟨3608614,3888939⟩,
  ⟨3608572,3888901⟩,
  ⟨3608531,3888864⟩,
  ⟨3608489,3888826⟩,
  ⟨3608448,3888789⟩,
  ⟨3608406,3888751⟩,
  ⟨3608364,3888714⟩,
  ⟨3608323,3888676⟩,
  ⟨3608281,3888638⟩,
  ⟨3608240,3888601⟩,
  ⟨3608198,3888563⟩,
  ⟨3608156,3888526⟩,
  ⟨3608115,3888488⟩,
  ⟨3608073,3888451⟩,
  ⟨3608032,3888413⟩,
  ⟨3607990,3888375⟩
]

theorem screenB546400Block12896_12928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12896 screenB546400Boundary12928 screenB546400Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12896 screenB546400Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12928_12960 : List CellEndpoint := [
  ⟨3607949,3888338⟩,
  ⟨3607907,3888300⟩,
  ⟨3607866,3888263⟩,
  ⟨3607824,3888225⟩,
  ⟨3607782,3888188⟩,
  ⟨3607741,3888150⟩,
  ⟨3607699,3888113⟩,
  ⟨3607658,3888075⟩,
  ⟨3607616,3888037⟩,
  ⟨3607575,3888000⟩,
  ⟨3607533,3887962⟩,
  ⟨3607492,3887925⟩,
  ⟨3607450,3887887⟩,
  ⟨3607409,3887850⟩,
  ⟨3607367,3887812⟩,
  ⟨3607326,3887775⟩,
  ⟨3607284,3887737⟩,
  ⟨3607243,3887700⟩,
  ⟨3607201,3887662⟩,
  ⟨3607160,3887625⟩,
  ⟨3607118,3887587⟩,
  ⟨3607077,3887550⟩,
  ⟨3607035,3887512⟩,
  ⟨3606994,3887475⟩,
  ⟨3606952,3887437⟩,
  ⟨3606911,3887400⟩,
  ⟨3606869,3887362⟩,
  ⟨3606828,3887325⟩,
  ⟨3606786,3887287⟩,
  ⟨3606745,3887250⟩,
  ⟨3606703,3887212⟩,
  ⟨3606662,3887175⟩
]

theorem screenB546400Block12928_12960 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12928 screenB546400Boundary12960 screenB546400Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12928 screenB546400Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12960_12992 : List CellEndpoint := [
  ⟨3606620,3887137⟩,
  ⟨3606579,3887100⟩,
  ⟨3606537,3887062⟩,
  ⟨3606496,3887025⟩,
  ⟨3606454,3886987⟩,
  ⟨3606413,3886950⟩,
  ⟨3606371,3886913⟩,
  ⟨3606330,3886875⟩,
  ⟨3606289,3886838⟩,
  ⟨3606247,3886800⟩,
  ⟨3606206,3886763⟩,
  ⟨3606164,3886725⟩,
  ⟨3606123,3886688⟩,
  ⟨3606081,3886650⟩,
  ⟨3606040,3886613⟩,
  ⟨3605998,3886576⟩,
  ⟨3605957,3886538⟩,
  ⟨3605916,3886501⟩,
  ⟨3605874,3886463⟩,
  ⟨3605833,3886426⟩,
  ⟨3605791,3886388⟩,
  ⟨3605750,3886351⟩,
  ⟨3605708,3886314⟩,
  ⟨3605667,3886276⟩,
  ⟨3605626,3886239⟩,
  ⟨3605584,3886201⟩,
  ⟨3605543,3886164⟩,
  ⟨3605501,3886126⟩,
  ⟨3605460,3886089⟩,
  ⟨3605419,3886052⟩,
  ⟨3605377,3886014⟩,
  ⟨3605336,3885977⟩
]

theorem screenB546400Block12960_12992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12960 screenB546400Boundary12992 screenB546400Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12960 screenB546400Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12992_13024 : List CellEndpoint := [
  ⟨3605294,3885940⟩,
  ⟨3605253,3885902⟩,
  ⟨3605212,3885865⟩,
  ⟨3605170,3885827⟩,
  ⟨3605129,3885790⟩,
  ⟨3605087,3885753⟩,
  ⟨3605046,3885715⟩,
  ⟨3605005,3885678⟩,
  ⟨3604963,3885640⟩,
  ⟨3604922,3885603⟩,
  ⟨3604881,3885566⟩,
  ⟨3604839,3885528⟩,
  ⟨3604798,3885491⟩,
  ⟨3604756,3885454⟩,
  ⟨3604715,3885416⟩,
  ⟨3604674,3885379⟩,
  ⟨3604632,3885342⟩,
  ⟨3604591,3885304⟩,
  ⟨3604550,3885267⟩,
  ⟨3604508,3885230⟩,
  ⟨3604467,3885192⟩,
  ⟨3604426,3885155⟩,
  ⟨3604384,3885118⟩,
  ⟨3604343,3885080⟩,
  ⟨3604302,3885043⟩,
  ⟨3604260,3885006⟩,
  ⟨3604219,3884968⟩,
  ⟨3604178,3884931⟩,
  ⟨3604136,3884894⟩,
  ⟨3604095,3884856⟩,
  ⟨3604054,3884819⟩,
  ⟨3604012,3884782⟩
]

theorem screenB546400Block12992_13024 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12992 screenB546400Boundary13024 screenB546400Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 12992 screenB546400Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13024_13056 : List CellEndpoint := [
  ⟨3603971,3884744⟩,
  ⟨3603930,3884707⟩,
  ⟨3603888,3884670⟩,
  ⟨3603847,3884632⟩,
  ⟨3603806,3884595⟩,
  ⟨3603764,3884558⟩,
  ⟨3603723,3884520⟩,
  ⟨3603682,3884483⟩,
  ⟨3603640,3884446⟩,
  ⟨3603599,3884409⟩,
  ⟨3603558,3884371⟩,
  ⟨3603517,3884334⟩,
  ⟨3603475,3884297⟩,
  ⟨3603434,3884259⟩,
  ⟨3603393,3884222⟩,
  ⟨3603351,3884185⟩,
  ⟨3603310,3884148⟩,
  ⟨3603269,3884110⟩,
  ⟨3603228,3884073⟩,
  ⟨3603186,3884036⟩,
  ⟨3603145,3883999⟩,
  ⟨3603104,3883961⟩,
  ⟨3603062,3883924⟩,
  ⟨3603021,3883887⟩,
  ⟨3602980,3883850⟩,
  ⟨3602939,3883812⟩,
  ⟨3602897,3883775⟩,
  ⟨3602856,3883738⟩,
  ⟨3602815,3883701⟩,
  ⟨3602774,3883663⟩,
  ⟨3602732,3883626⟩,
  ⟨3602691,3883589⟩
]

theorem screenB546400Block13024_13056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13024 screenB546400Boundary13056 screenB546400Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13024 screenB546400Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13056_13088 : List CellEndpoint := [
  ⟨3602650,3883552⟩,
  ⟨3602609,3883514⟩,
  ⟨3602568,3883477⟩,
  ⟨3602526,3883440⟩,
  ⟨3602485,3883403⟩,
  ⟨3602444,3883366⟩,
  ⟨3602403,3883328⟩,
  ⟨3602361,3883291⟩,
  ⟨3602320,3883254⟩,
  ⟨3602279,3883217⟩,
  ⟨3602238,3883179⟩,
  ⟨3602197,3883142⟩,
  ⟨3602155,3883105⟩,
  ⟨3602114,3883068⟩,
  ⟨3602073,3883031⟩,
  ⟨3602032,3882994⟩,
  ⟨3601991,3882956⟩,
  ⟨3601949,3882919⟩,
  ⟨3601908,3882882⟩,
  ⟨3601867,3882845⟩,
  ⟨3601826,3882808⟩,
  ⟨3601785,3882770⟩,
  ⟨3601743,3882733⟩,
  ⟨3601702,3882696⟩,
  ⟨3601661,3882659⟩,
  ⟨3601620,3882622⟩,
  ⟨3601579,3882585⟩,
  ⟨3601538,3882547⟩,
  ⟨3601496,3882510⟩,
  ⟨3601455,3882473⟩,
  ⟨3601414,3882436⟩,
  ⟨3601373,3882399⟩
]

theorem screenB546400Block13056_13088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13056 screenB546400Boundary13088 screenB546400Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13056 screenB546400Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13088_13120 : List CellEndpoint := [
  ⟨3601332,3882362⟩,
  ⟨3601291,3882324⟩,
  ⟨3601249,3882287⟩,
  ⟨3601208,3882250⟩,
  ⟨3601167,3882213⟩,
  ⟨3601126,3882176⟩,
  ⟨3601085,3882139⟩,
  ⟨3601044,3882102⟩,
  ⟨3601003,3882065⟩,
  ⟨3600961,3882027⟩,
  ⟨3600920,3881990⟩,
  ⟨3600879,3881953⟩,
  ⟨3600838,3881916⟩,
  ⟨3600797,3881879⟩,
  ⟨3600756,3881842⟩,
  ⟨3600715,3881805⟩,
  ⟨3600674,3881768⟩,
  ⟨3600632,3881730⟩,
  ⟨3600591,3881693⟩,
  ⟨3600550,3881656⟩,
  ⟨3600509,3881619⟩,
  ⟨3600468,3881582⟩,
  ⟨3600427,3881545⟩,
  ⟨3600386,3881508⟩,
  ⟨3600345,3881471⟩,
  ⟨3600304,3881434⟩,
  ⟨3600262,3881397⟩,
  ⟨3600221,3881360⟩,
  ⟨3600180,3881322⟩,
  ⟨3600139,3881285⟩,
  ⟨3600098,3881248⟩,
  ⟨3600057,3881211⟩
]

theorem screenB546400Block13088_13120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13088 screenB546400Boundary13120 screenB546400Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13088 screenB546400Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13120_13152 : List CellEndpoint := [
  ⟨3600016,3881174⟩,
  ⟨3599975,3881137⟩,
  ⟨3599934,3881100⟩,
  ⟨3599893,3881063⟩,
  ⟨3599852,3881026⟩,
  ⟨3599811,3880989⟩,
  ⟨3599770,3880952⟩,
  ⟨3599728,3880915⟩,
  ⟨3599687,3880878⟩,
  ⟨3599646,3880841⟩,
  ⟨3599605,3880804⟩,
  ⟨3599564,3880767⟩,
  ⟨3599523,3880730⟩,
  ⟨3599482,3880693⟩,
  ⟨3599441,3880655⟩,
  ⟨3599400,3880618⟩,
  ⟨3599359,3880581⟩,
  ⟨3599318,3880544⟩,
  ⟨3599277,3880507⟩,
  ⟨3599236,3880470⟩,
  ⟨3599195,3880433⟩,
  ⟨3599154,3880396⟩,
  ⟨3599113,3880359⟩,
  ⟨3599072,3880322⟩,
  ⟨3599031,3880285⟩,
  ⟨3598990,3880248⟩,
  ⟨3598949,3880211⟩,
  ⟨3598908,3880174⟩,
  ⟨3598867,3880137⟩,
  ⟨3598826,3880100⟩,
  ⟨3598785,3880063⟩,
  ⟨3598744,3880026⟩
]

theorem screenB546400Block13120_13152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13120 screenB546400Boundary13152 screenB546400Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13120 screenB546400Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13152_13184 : List CellEndpoint := [
  ⟨3598703,3879989⟩,
  ⟨3598662,3879952⟩,
  ⟨3598621,3879915⟩,
  ⟨3598580,3879878⟩,
  ⟨3598539,3879841⟩,
  ⟨3598498,3879804⟩,
  ⟨3598457,3879767⟩,
  ⟨3598416,3879730⟩,
  ⟨3598375,3879693⟩,
  ⟨3598334,3879657⟩,
  ⟨3598293,3879620⟩,
  ⟨3598252,3879583⟩,
  ⟨3598211,3879546⟩,
  ⟨3598170,3879509⟩,
  ⟨3598129,3879472⟩,
  ⟨3598088,3879435⟩,
  ⟨3598047,3879398⟩,
  ⟨3598006,3879361⟩,
  ⟨3597965,3879324⟩,
  ⟨3597924,3879287⟩,
  ⟨3597883,3879250⟩,
  ⟨3597842,3879213⟩,
  ⟨3597801,3879176⟩,
  ⟨3597760,3879139⟩,
  ⟨3597719,3879102⟩,
  ⟨3597678,3879065⟩,
  ⟨3597638,3879028⟩,
  ⟨3597597,3878992⟩,
  ⟨3597556,3878955⟩,
  ⟨3597515,3878918⟩,
  ⟨3597474,3878881⟩,
  ⟨3597433,3878844⟩
]

theorem screenB546400Block13152_13184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13152 screenB546400Boundary13184 screenB546400Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13152 screenB546400Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13184_13216 : List CellEndpoint := [
  ⟨3597392,3878807⟩,
  ⟨3597351,3878770⟩,
  ⟨3597310,3878733⟩,
  ⟨3597269,3878696⟩,
  ⟨3597228,3878659⟩,
  ⟨3597187,3878622⟩,
  ⟨3597146,3878586⟩,
  ⟨3597106,3878549⟩,
  ⟨3597065,3878512⟩,
  ⟨3597024,3878475⟩,
  ⟨3596983,3878438⟩,
  ⟨3596942,3878401⟩,
  ⟨3596901,3878364⟩,
  ⟨3596860,3878327⟩,
  ⟨3596819,3878291⟩,
  ⟨3596778,3878254⟩,
  ⟨3596737,3878217⟩,
  ⟨3596697,3878180⟩,
  ⟨3596656,3878143⟩,
  ⟨3596615,3878106⟩,
  ⟨3596574,3878069⟩,
  ⟨3596533,3878032⟩,
  ⟨3596492,3877996⟩,
  ⟨3596451,3877959⟩,
  ⟨3596411,3877922⟩,
  ⟨3596370,3877885⟩,
  ⟨3596329,3877848⟩,
  ⟨3596288,3877811⟩,
  ⟨3596247,3877775⟩,
  ⟨3596206,3877738⟩,
  ⟨3596165,3877701⟩,
  ⟨3596125,3877664⟩
]

theorem screenB546400Block13184_13216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13184 screenB546400Boundary13216 screenB546400Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13184 screenB546400Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13216_13248 : List CellEndpoint := [
  ⟨3596084,3877627⟩,
  ⟨3596043,3877590⟩,
  ⟨3596002,3877554⟩,
  ⟨3595961,3877517⟩,
  ⟨3595920,3877480⟩,
  ⟨3595879,3877443⟩,
  ⟨3595839,3877406⟩,
  ⟨3595798,3877369⟩,
  ⟨3595757,3877333⟩,
  ⟨3595716,3877296⟩,
  ⟨3595675,3877259⟩,
  ⟨3595635,3877222⟩,
  ⟨3595594,3877185⟩,
  ⟨3595553,3877149⟩,
  ⟨3595512,3877112⟩,
  ⟨3595471,3877075⟩,
  ⟨3595430,3877038⟩,
  ⟨3595390,3877001⟩,
  ⟨3595349,3876965⟩,
  ⟨3595308,3876928⟩,
  ⟨3595267,3876891⟩,
  ⟨3595226,3876854⟩,
  ⟨3595186,3876818⟩,
  ⟨3595145,3876781⟩,
  ⟨3595104,3876744⟩,
  ⟨3595063,3876707⟩,
  ⟨3595023,3876670⟩,
  ⟨3594982,3876634⟩,
  ⟨3594941,3876597⟩,
  ⟨3594900,3876560⟩,
  ⟨3594859,3876523⟩,
  ⟨3594819,3876487⟩
]

theorem screenB546400Block13216_13248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13216 screenB546400Boundary13248 screenB546400Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13216 screenB546400Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13248_13280 : List CellEndpoint := [
  ⟨3594778,3876450⟩,
  ⟨3594737,3876413⟩,
  ⟨3594696,3876376⟩,
  ⟨3594656,3876340⟩,
  ⟨3594615,3876303⟩,
  ⟨3594574,3876266⟩,
  ⟨3594533,3876229⟩,
  ⟨3594493,3876193⟩,
  ⟨3594452,3876156⟩,
  ⟨3594411,3876119⟩,
  ⟨3594370,3876083⟩,
  ⟨3594330,3876046⟩,
  ⟨3594289,3876009⟩,
  ⟨3594248,3875972⟩,
  ⟨3594207,3875936⟩,
  ⟨3594167,3875899⟩,
  ⟨3594126,3875862⟩,
  ⟨3594085,3875826⟩,
  ⟨3594044,3875789⟩,
  ⟨3594004,3875752⟩,
  ⟨3593963,3875715⟩,
  ⟨3593922,3875679⟩,
  ⟨3593882,3875642⟩,
  ⟨3593841,3875605⟩,
  ⟨3593800,3875569⟩,
  ⟨3593759,3875532⟩,
  ⟨3593719,3875495⟩,
  ⟨3593678,3875459⟩,
  ⟨3593637,3875422⟩,
  ⟨3593597,3875385⟩,
  ⟨3593556,3875349⟩,
  ⟨3593515,3875312⟩
]

theorem screenB546400Block13248_13280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13248 screenB546400Boundary13280 screenB546400Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13248 screenB546400Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows13280_13312 : List CellEndpoint := [
  ⟨3593475,3875275⟩,
  ⟨3593434,3875239⟩,
  ⟨3593393,3875202⟩,
  ⟨3593353,3875165⟩,
  ⟨3593312,3875129⟩,
  ⟨3593271,3875092⟩,
  ⟨3593230,3875055⟩,
  ⟨3593190,3875019⟩,
  ⟨3593149,3874982⟩,
  ⟨3593108,3874945⟩,
  ⟨3593068,3874909⟩,
  ⟨3593027,3874872⟩,
  ⟨3592986,3874835⟩,
  ⟨3592946,3874799⟩,
  ⟨3592905,3874762⟩,
  ⟨3592865,3874725⟩,
  ⟨3592824,3874689⟩,
  ⟨3592783,3874652⟩,
  ⟨3592743,3874616⟩,
  ⟨3592702,3874579⟩,
  ⟨3592661,3874542⟩,
  ⟨3592621,3874506⟩,
  ⟨3592580,3874469⟩,
  ⟨3592539,3874432⟩,
  ⟨3592499,3874396⟩,
  ⟨3592458,3874359⟩,
  ⟨3592417,3874323⟩,
  ⟨3592377,3874286⟩,
  ⟨3592336,3874249⟩,
  ⟨3592296,3874213⟩,
  ⟨3592255,3874176⟩,
  ⟨3592214,3874140⟩
]

theorem screenB546400Block13280_13312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13280 screenB546400Boundary13312 screenB546400Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 13280 screenB546400Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows12288_12352 : List CellEndpoint := screenB546400Rows12288_12320++screenB546400Rows12320_12352
theorem screenB546400Block12288_12352 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary12352 screenB546400Rows12288_12352 :=
  screenB546400Block12288_12320.append screenB546400Block12320_12352

def screenB546400Rows12352_12416 : List CellEndpoint := screenB546400Rows12352_12384++screenB546400Rows12384_12416
theorem screenB546400Block12352_12416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12352 screenB546400Boundary12416 screenB546400Rows12352_12416 :=
  screenB546400Block12352_12384.append screenB546400Block12384_12416

def screenB546400Rows12288_12416 : List CellEndpoint := screenB546400Rows12288_12352++screenB546400Rows12352_12416
theorem screenB546400Block12288_12416 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary12416 screenB546400Rows12288_12416 :=
  screenB546400Block12288_12352.append screenB546400Block12352_12416

def screenB546400Rows12416_12480 : List CellEndpoint := screenB546400Rows12416_12448++screenB546400Rows12448_12480
theorem screenB546400Block12416_12480 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12416 screenB546400Boundary12480 screenB546400Rows12416_12480 :=
  screenB546400Block12416_12448.append screenB546400Block12448_12480

def screenB546400Rows12480_12544 : List CellEndpoint := screenB546400Rows12480_12512++screenB546400Rows12512_12544
theorem screenB546400Block12480_12544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12480 screenB546400Boundary12544 screenB546400Rows12480_12544 :=
  screenB546400Block12480_12512.append screenB546400Block12512_12544

def screenB546400Rows12416_12544 : List CellEndpoint := screenB546400Rows12416_12480++screenB546400Rows12480_12544
theorem screenB546400Block12416_12544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12416 screenB546400Boundary12544 screenB546400Rows12416_12544 :=
  screenB546400Block12416_12480.append screenB546400Block12480_12544

def screenB546400Rows12288_12544 : List CellEndpoint := screenB546400Rows12288_12416++screenB546400Rows12416_12544
theorem screenB546400Block12288_12544 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary12544 screenB546400Rows12288_12544 :=
  screenB546400Block12288_12416.append screenB546400Block12416_12544

def screenB546400Rows12544_12608 : List CellEndpoint := screenB546400Rows12544_12576++screenB546400Rows12576_12608
theorem screenB546400Block12544_12608 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12544 screenB546400Boundary12608 screenB546400Rows12544_12608 :=
  screenB546400Block12544_12576.append screenB546400Block12576_12608

def screenB546400Rows12608_12672 : List CellEndpoint := screenB546400Rows12608_12640++screenB546400Rows12640_12672
theorem screenB546400Block12608_12672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12608 screenB546400Boundary12672 screenB546400Rows12608_12672 :=
  screenB546400Block12608_12640.append screenB546400Block12640_12672

def screenB546400Rows12544_12672 : List CellEndpoint := screenB546400Rows12544_12608++screenB546400Rows12608_12672
theorem screenB546400Block12544_12672 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12544 screenB546400Boundary12672 screenB546400Rows12544_12672 :=
  screenB546400Block12544_12608.append screenB546400Block12608_12672

def screenB546400Rows12672_12736 : List CellEndpoint := screenB546400Rows12672_12704++screenB546400Rows12704_12736
theorem screenB546400Block12672_12736 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12672 screenB546400Boundary12736 screenB546400Rows12672_12736 :=
  screenB546400Block12672_12704.append screenB546400Block12704_12736

def screenB546400Rows12736_12800 : List CellEndpoint := screenB546400Rows12736_12768++screenB546400Rows12768_12800
theorem screenB546400Block12736_12800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12736 screenB546400Boundary12800 screenB546400Rows12736_12800 :=
  screenB546400Block12736_12768.append screenB546400Block12768_12800

def screenB546400Rows12672_12800 : List CellEndpoint := screenB546400Rows12672_12736++screenB546400Rows12736_12800
theorem screenB546400Block12672_12800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12672 screenB546400Boundary12800 screenB546400Rows12672_12800 :=
  screenB546400Block12672_12736.append screenB546400Block12736_12800

def screenB546400Rows12544_12800 : List CellEndpoint := screenB546400Rows12544_12672++screenB546400Rows12672_12800
theorem screenB546400Block12544_12800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12544 screenB546400Boundary12800 screenB546400Rows12544_12800 :=
  screenB546400Block12544_12672.append screenB546400Block12672_12800

def screenB546400Rows12288_12800 : List CellEndpoint := screenB546400Rows12288_12544++screenB546400Rows12544_12800
theorem screenB546400Block12288_12800 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary12800 screenB546400Rows12288_12800 :=
  screenB546400Block12288_12544.append screenB546400Block12544_12800

def screenB546400Rows12800_12864 : List CellEndpoint := screenB546400Rows12800_12832++screenB546400Rows12832_12864
theorem screenB546400Block12800_12864 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12800 screenB546400Boundary12864 screenB546400Rows12800_12864 :=
  screenB546400Block12800_12832.append screenB546400Block12832_12864

def screenB546400Rows12864_12928 : List CellEndpoint := screenB546400Rows12864_12896++screenB546400Rows12896_12928
theorem screenB546400Block12864_12928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12864 screenB546400Boundary12928 screenB546400Rows12864_12928 :=
  screenB546400Block12864_12896.append screenB546400Block12896_12928

def screenB546400Rows12800_12928 : List CellEndpoint := screenB546400Rows12800_12864++screenB546400Rows12864_12928
theorem screenB546400Block12800_12928 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12800 screenB546400Boundary12928 screenB546400Rows12800_12928 :=
  screenB546400Block12800_12864.append screenB546400Block12864_12928

def screenB546400Rows12928_12992 : List CellEndpoint := screenB546400Rows12928_12960++screenB546400Rows12960_12992
theorem screenB546400Block12928_12992 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12928 screenB546400Boundary12992 screenB546400Rows12928_12992 :=
  screenB546400Block12928_12960.append screenB546400Block12960_12992

def screenB546400Rows12992_13056 : List CellEndpoint := screenB546400Rows12992_13024++screenB546400Rows13024_13056
theorem screenB546400Block12992_13056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12992 screenB546400Boundary13056 screenB546400Rows12992_13056 :=
  screenB546400Block12992_13024.append screenB546400Block13024_13056

def screenB546400Rows12928_13056 : List CellEndpoint := screenB546400Rows12928_12992++screenB546400Rows12992_13056
theorem screenB546400Block12928_13056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12928 screenB546400Boundary13056 screenB546400Rows12928_13056 :=
  screenB546400Block12928_12992.append screenB546400Block12992_13056

def screenB546400Rows12800_13056 : List CellEndpoint := screenB546400Rows12800_12928++screenB546400Rows12928_13056
theorem screenB546400Block12800_13056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12800 screenB546400Boundary13056 screenB546400Rows12800_13056 :=
  screenB546400Block12800_12928.append screenB546400Block12928_13056

def screenB546400Rows13056_13120 : List CellEndpoint := screenB546400Rows13056_13088++screenB546400Rows13088_13120
theorem screenB546400Block13056_13120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13056 screenB546400Boundary13120 screenB546400Rows13056_13120 :=
  screenB546400Block13056_13088.append screenB546400Block13088_13120

def screenB546400Rows13120_13184 : List CellEndpoint := screenB546400Rows13120_13152++screenB546400Rows13152_13184
theorem screenB546400Block13120_13184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13120 screenB546400Boundary13184 screenB546400Rows13120_13184 :=
  screenB546400Block13120_13152.append screenB546400Block13152_13184

def screenB546400Rows13056_13184 : List CellEndpoint := screenB546400Rows13056_13120++screenB546400Rows13120_13184
theorem screenB546400Block13056_13184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13056 screenB546400Boundary13184 screenB546400Rows13056_13184 :=
  screenB546400Block13056_13120.append screenB546400Block13120_13184

def screenB546400Rows13184_13248 : List CellEndpoint := screenB546400Rows13184_13216++screenB546400Rows13216_13248
theorem screenB546400Block13184_13248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13184 screenB546400Boundary13248 screenB546400Rows13184_13248 :=
  screenB546400Block13184_13216.append screenB546400Block13216_13248

def screenB546400Rows13248_13312 : List CellEndpoint := screenB546400Rows13248_13280++screenB546400Rows13280_13312
theorem screenB546400Block13248_13312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13248 screenB546400Boundary13312 screenB546400Rows13248_13312 :=
  screenB546400Block13248_13280.append screenB546400Block13280_13312

def screenB546400Rows13184_13312 : List CellEndpoint := screenB546400Rows13184_13248++screenB546400Rows13248_13312
theorem screenB546400Block13184_13312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13184 screenB546400Boundary13312 screenB546400Rows13184_13312 :=
  screenB546400Block13184_13248.append screenB546400Block13248_13312

def screenB546400Rows13056_13312 : List CellEndpoint := screenB546400Rows13056_13184++screenB546400Rows13184_13312
theorem screenB546400Block13056_13312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary13056 screenB546400Boundary13312 screenB546400Rows13056_13312 :=
  screenB546400Block13056_13184.append screenB546400Block13184_13312

def screenB546400Rows12800_13312 : List CellEndpoint := screenB546400Rows12800_13056++screenB546400Rows13056_13312
theorem screenB546400Block12800_13312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12800 screenB546400Boundary13312 screenB546400Rows12800_13312 :=
  screenB546400Block12800_13056.append screenB546400Block13056_13312

def screenB546400Rows12288_13312 : List CellEndpoint := screenB546400Rows12288_12800++screenB546400Rows12800_13312
theorem screenB546400Block12288_13312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary12288 screenB546400Boundary13312 screenB546400Rows12288_13312 :=
  screenB546400Block12288_12800.append screenB546400Block12800_13312

end V8.RealModel.ScreenGrid
