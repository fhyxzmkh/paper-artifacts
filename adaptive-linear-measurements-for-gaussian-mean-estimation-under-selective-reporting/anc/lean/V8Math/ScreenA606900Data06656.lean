import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows06656_06688 : List CellEndpoint := [
  ⟨3968822,4223414⟩,
  ⟨3968751,4223346⟩,
  ⟨3968679,4223279⟩,
  ⟨3968607,4223211⟩,
  ⟨3968536,4223143⟩,
  ⟨3968464,4223076⟩,
  ⟨3968392,4223008⟩,
  ⟨3968321,4222940⟩,
  ⟨3968249,4222873⟩,
  ⟨3968178,4222805⟩,
  ⟨3968106,4222738⟩,
  ⟨3968034,4222670⟩,
  ⟨3967963,4222602⟩,
  ⟨3967891,4222535⟩,
  ⟨3967820,4222467⟩,
  ⟨3967748,4222400⟩,
  ⟨3967677,4222332⟩,
  ⟨3967605,4222265⟩,
  ⟨3967534,4222197⟩,
  ⟨3967462,4222130⟩,
  ⟨3967391,4222062⟩,
  ⟨3967319,4221995⟩,
  ⟨3967248,4221927⟩,
  ⟨3967176,4221860⟩,
  ⟨3967105,4221792⟩,
  ⟨3967033,4221725⟩,
  ⟨3966962,4221657⟩,
  ⟨3966890,4221590⟩,
  ⟨3966819,4221522⟩,
  ⟨3966748,4221455⟩,
  ⟨3966676,4221387⟩,
  ⟨3966605,4221320⟩
]

theorem screenA606900Block06656_06688 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06656 screenA606900Boundary06688 screenA606900Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6656 screenA606900Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06688_06720 : List CellEndpoint := [
  ⟨3966534,4221253⟩,
  ⟨3966462,4221185⟩,
  ⟨3966391,4221118⟩,
  ⟨3966319,4221050⟩,
  ⟨3966248,4220983⟩,
  ⟨3966177,4220916⟩,
  ⟨3966105,4220848⟩,
  ⟨3966034,4220781⟩,
  ⟨3965963,4220714⟩,
  ⟨3965891,4220646⟩,
  ⟨3965820,4220579⟩,
  ⟨3965749,4220512⟩,
  ⟨3965678,4220444⟩,
  ⟨3965606,4220377⟩,
  ⟨3965535,4220310⟩,
  ⟨3965464,4220243⟩,
  ⟨3965393,4220175⟩,
  ⟨3965321,4220108⟩,
  ⟨3965250,4220041⟩,
  ⟨3965179,4219974⟩,
  ⟨3965108,4219906⟩,
  ⟨3965037,4219839⟩,
  ⟨3964965,4219772⟩,
  ⟨3964894,4219705⟩,
  ⟨3964823,4219638⟩,
  ⟨3964752,4219570⟩,
  ⟨3964681,4219503⟩,
  ⟨3964610,4219436⟩,
  ⟨3964539,4219369⟩,
  ⟨3964468,4219302⟩,
  ⟨3964396,4219235⟩,
  ⟨3964325,4219168⟩
]

theorem screenA606900Block06688_06720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06688 screenA606900Boundary06720 screenA606900Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6688 screenA606900Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06720_06752 : List CellEndpoint := [
  ⟨3964254,4219100⟩,
  ⟨3964183,4219033⟩,
  ⟨3964112,4218966⟩,
  ⟨3964041,4218899⟩,
  ⟨3963970,4218832⟩,
  ⟨3963899,4218765⟩,
  ⟨3963828,4218698⟩,
  ⟨3963757,4218631⟩,
  ⟨3963686,4218564⟩,
  ⟨3963615,4218497⟩,
  ⟨3963544,4218430⟩,
  ⟨3963473,4218363⟩,
  ⟨3963402,4218296⟩,
  ⟨3963331,4218229⟩,
  ⟨3963260,4218162⟩,
  ⟨3963189,4218095⟩,
  ⟨3963118,4218028⟩,
  ⟨3963047,4217961⟩,
  ⟨3962976,4217894⟩,
  ⟨3962906,4217827⟩,
  ⟨3962835,4217760⟩,
  ⟨3962764,4217693⟩,
  ⟨3962693,4217626⟩,
  ⟨3962622,4217559⟩,
  ⟨3962551,4217492⟩,
  ⟨3962480,4217426⟩,
  ⟨3962409,4217359⟩,
  ⟨3962339,4217292⟩,
  ⟨3962268,4217225⟩,
  ⟨3962197,4217158⟩,
  ⟨3962126,4217091⟩,
  ⟨3962055,4217024⟩
]

theorem screenA606900Block06720_06752 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06720 screenA606900Boundary06752 screenA606900Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6720 screenA606900Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06752_06784 : List CellEndpoint := [
  ⟨3961985,4216958⟩,
  ⟨3961914,4216891⟩,
  ⟨3961843,4216824⟩,
  ⟨3961772,4216757⟩,
  ⟨3961702,4216690⟩,
  ⟨3961631,4216624⟩,
  ⟨3961560,4216557⟩,
  ⟨3961489,4216490⟩,
  ⟨3961419,4216423⟩,
  ⟨3961348,4216357⟩,
  ⟨3961277,4216290⟩,
  ⟨3961207,4216223⟩,
  ⟨3961136,4216156⟩,
  ⟨3961065,4216090⟩,
  ⟨3960995,4216023⟩,
  ⟨3960924,4215956⟩,
  ⟨3960853,4215890⟩,
  ⟨3960783,4215823⟩,
  ⟨3960712,4215756⟩,
  ⟨3960642,4215690⟩,
  ⟨3960571,4215623⟩,
  ⟨3960500,4215556⟩,
  ⟨3960430,4215490⟩,
  ⟨3960359,4215423⟩,
  ⟨3960289,4215356⟩,
  ⟨3960218,4215290⟩,
  ⟨3960148,4215223⟩,
  ⟨3960077,4215157⟩,
  ⟨3960007,4215090⟩,
  ⟨3959936,4215024⟩,
  ⟨3959866,4214957⟩,
  ⟨3959795,4214890⟩
]

theorem screenA606900Block06752_06784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06752 screenA606900Boundary06784 screenA606900Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6752 screenA606900Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06784_06816 : List CellEndpoint := [
  ⟨3959725,4214824⟩,
  ⟨3959654,4214757⟩,
  ⟨3959584,4214691⟩,
  ⟨3959513,4214624⟩,
  ⟨3959443,4214558⟩,
  ⟨3959372,4214491⟩,
  ⟨3959302,4214425⟩,
  ⟨3959231,4214358⟩,
  ⟨3959161,4214292⟩,
  ⟨3959091,4214225⟩,
  ⟨3959020,4214159⟩,
  ⟨3958950,4214093⟩,
  ⟨3958879,4214026⟩,
  ⟨3958809,4213960⟩,
  ⟨3958739,4213893⟩,
  ⟨3958668,4213827⟩,
  ⟨3958598,4213760⟩,
  ⟨3958528,4213694⟩,
  ⟨3958457,4213628⟩,
  ⟨3958387,4213561⟩,
  ⟨3958317,4213495⟩,
  ⟨3958246,4213429⟩,
  ⟨3958176,4213362⟩,
  ⟨3958106,4213296⟩,
  ⟨3958036,4213230⟩,
  ⟨3957965,4213163⟩,
  ⟨3957895,4213097⟩,
  ⟨3957825,4213031⟩,
  ⟨3957755,4212964⟩,
  ⟨3957684,4212898⟩,
  ⟨3957614,4212832⟩,
  ⟨3957544,4212765⟩
]

theorem screenA606900Block06784_06816 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06784 screenA606900Boundary06816 screenA606900Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6784 screenA606900Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06816_06848 : List CellEndpoint := [
  ⟨3957474,4212699⟩,
  ⟨3957404,4212633⟩,
  ⟨3957333,4212567⟩,
  ⟨3957263,4212500⟩,
  ⟨3957193,4212434⟩,
  ⟨3957123,4212368⟩,
  ⟨3957053,4212302⟩,
  ⟨3956983,4212236⟩,
  ⟨3956913,4212169⟩,
  ⟨3956842,4212103⟩,
  ⟨3956772,4212037⟩,
  ⟨3956702,4211971⟩,
  ⟨3956632,4211905⟩,
  ⟨3956562,4211839⟩,
  ⟨3956492,4211773⟩,
  ⟨3956422,4211706⟩,
  ⟨3956352,4211640⟩,
  ⟨3956282,4211574⟩,
  ⟨3956212,4211508⟩,
  ⟨3956142,4211442⟩,
  ⟨3956072,4211376⟩,
  ⟨3956002,4211310⟩,
  ⟨3955932,4211244⟩,
  ⟨3955862,4211178⟩,
  ⟨3955792,4211112⟩,
  ⟨3955722,4211046⟩,
  ⟨3955652,4210980⟩,
  ⟨3955582,4210914⟩,
  ⟨3955512,4210848⟩,
  ⟨3955442,4210782⟩,
  ⟨3955372,4210716⟩,
  ⟨3955302,4210650⟩
]

theorem screenA606900Block06816_06848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06816 screenA606900Boundary06848 screenA606900Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6816 screenA606900Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06848_06880 : List CellEndpoint := [
  ⟨3955232,4210584⟩,
  ⟨3955162,4210518⟩,
  ⟨3955092,4210452⟩,
  ⟨3955023,4210386⟩,
  ⟨3954953,4210320⟩,
  ⟨3954883,4210254⟩,
  ⟨3954813,4210188⟩,
  ⟨3954743,4210122⟩,
  ⟨3954673,4210056⟩,
  ⟨3954603,4209990⟩,
  ⟨3954534,4209924⟩,
  ⟨3954464,4209858⟩,
  ⟨3954394,4209792⟩,
  ⟨3954324,4209727⟩,
  ⟨3954255,4209661⟩,
  ⟨3954185,4209595⟩,
  ⟨3954115,4209529⟩,
  ⟨3954045,4209463⟩,
  ⟨3953975,4209397⟩,
  ⟨3953906,4209332⟩,
  ⟨3953836,4209266⟩,
  ⟨3953766,4209200⟩,
  ⟨3953697,4209134⟩,
  ⟨3953627,4209068⟩,
  ⟨3953557,4209003⟩,
  ⟨3953488,4208937⟩,
  ⟨3953418,4208871⟩,
  ⟨3953348,4208805⟩,
  ⟨3953279,4208740⟩,
  ⟨3953209,4208674⟩,
  ⟨3953139,4208608⟩,
  ⟨3953070,4208542⟩
]

theorem screenA606900Block06848_06880 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06848 screenA606900Boundary06880 screenA606900Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6848 screenA606900Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06880_06912 : List CellEndpoint := [
  ⟨3953000,4208477⟩,
  ⟨3952930,4208411⟩,
  ⟨3952861,4208345⟩,
  ⟨3952791,4208280⟩,
  ⟨3952722,4208214⟩,
  ⟨3952652,4208148⟩,
  ⟨3952582,4208083⟩,
  ⟨3952513,4208017⟩,
  ⟨3952443,4207951⟩,
  ⟨3952374,4207886⟩,
  ⟨3952304,4207820⟩,
  ⟨3952235,4207755⟩,
  ⟨3952165,4207689⟩,
  ⟨3952096,4207623⟩,
  ⟨3952026,4207558⟩,
  ⟨3951957,4207492⟩,
  ⟨3951887,4207427⟩,
  ⟨3951818,4207361⟩,
  ⟨3951748,4207296⟩,
  ⟨3951679,4207230⟩,
  ⟨3951610,4207165⟩,
  ⟨3951540,4207099⟩,
  ⟨3951471,4207033⟩,
  ⟨3951401,4206968⟩,
  ⟨3951332,4206902⟩,
  ⟨3951262,4206837⟩,
  ⟨3951193,4206772⟩,
  ⟨3951124,4206706⟩,
  ⟨3951054,4206641⟩,
  ⟨3950985,4206575⟩,
  ⟨3950916,4206510⟩,
  ⟨3950846,4206444⟩
]

theorem screenA606900Block06880_06912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06880 screenA606900Boundary06912 screenA606900Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6880 screenA606900Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06912_06944 : List CellEndpoint := [
  ⟨3950777,4206379⟩,
  ⟨3950708,4206313⟩,
  ⟨3950638,4206248⟩,
  ⟨3950569,4206183⟩,
  ⟨3950500,4206117⟩,
  ⟨3950430,4206052⟩,
  ⟨3950361,4205986⟩,
  ⟨3950292,4205921⟩,
  ⟨3950223,4205856⟩,
  ⟨3950153,4205790⟩,
  ⟨3950084,4205725⟩,
  ⟨3950015,4205660⟩,
  ⟨3949946,4205594⟩,
  ⟨3949876,4205529⟩,
  ⟨3949807,4205464⟩,
  ⟨3949738,4205398⟩,
  ⟨3949669,4205333⟩,
  ⟨3949600,4205268⟩,
  ⟨3949530,4205203⟩,
  ⟨3949461,4205137⟩,
  ⟨3949392,4205072⟩,
  ⟨3949323,4205007⟩,
  ⟨3949254,4204942⟩,
  ⟨3949185,4204876⟩,
  ⟨3949115,4204811⟩,
  ⟨3949046,4204746⟩,
  ⟨3948977,4204681⟩,
  ⟨3948908,4204615⟩,
  ⟨3948839,4204550⟩,
  ⟨3948770,4204485⟩,
  ⟨3948701,4204420⟩,
  ⟨3948632,4204355⟩
]

theorem screenA606900Block06912_06944 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06912 screenA606900Boundary06944 screenA606900Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6912 screenA606900Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06944_06976 : List CellEndpoint := [
  ⟨3948563,4204290⟩,
  ⟨3948494,4204224⟩,
  ⟨3948425,4204159⟩,
  ⟨3948356,4204094⟩,
  ⟨3948287,4204029⟩,
  ⟨3948218,4203964⟩,
  ⟨3948149,4203899⟩,
  ⟨3948080,4203834⟩,
  ⟨3948011,4203769⟩,
  ⟨3947942,4203704⟩,
  ⟨3947873,4203639⟩,
  ⟨3947804,4203573⟩,
  ⟨3947735,4203508⟩,
  ⟨3947666,4203443⟩,
  ⟨3947597,4203378⟩,
  ⟨3947528,4203313⟩,
  ⟨3947459,4203248⟩,
  ⟨3947390,4203183⟩,
  ⟨3947321,4203118⟩,
  ⟨3947252,4203053⟩,
  ⟨3947183,4202988⟩,
  ⟨3947115,4202923⟩,
  ⟨3947046,4202858⟩,
  ⟨3946977,4202793⟩,
  ⟨3946908,4202728⟩,
  ⟨3946839,4202663⟩,
  ⟨3946770,4202599⟩,
  ⟨3946702,4202534⟩,
  ⟨3946633,4202469⟩,
  ⟨3946564,4202404⟩,
  ⟨3946495,4202339⟩,
  ⟨3946426,4202274⟩
]

theorem screenA606900Block06944_06976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06944 screenA606900Boundary06976 screenA606900Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6944 screenA606900Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06976_07008 : List CellEndpoint := [
  ⟨3946358,4202209⟩,
  ⟨3946289,4202144⟩,
  ⟨3946220,4202079⟩,
  ⟨3946151,4202014⟩,
  ⟨3946083,4201950⟩,
  ⟨3946014,4201885⟩,
  ⟨3945945,4201820⟩,
  ⟨3945876,4201755⟩,
  ⟨3945808,4201690⟩,
  ⟨3945739,4201625⟩,
  ⟨3945670,4201561⟩,
  ⟨3945602,4201496⟩,
  ⟨3945533,4201431⟩,
  ⟨3945464,4201366⟩,
  ⟨3945396,4201302⟩,
  ⟨3945327,4201237⟩,
  ⟨3945258,4201172⟩,
  ⟨3945190,4201107⟩,
  ⟨3945121,4201043⟩,
  ⟨3945052,4200978⟩,
  ⟨3944984,4200913⟩,
  ⟨3944915,4200848⟩,
  ⟨3944847,4200784⟩,
  ⟨3944778,4200719⟩,
  ⟨3944710,4200654⟩,
  ⟨3944641,4200590⟩,
  ⟨3944572,4200525⟩,
  ⟨3944504,4200460⟩,
  ⟨3944435,4200396⟩,
  ⟨3944367,4200331⟩,
  ⟨3944298,4200266⟩,
  ⟨3944230,4200202⟩
]

theorem screenA606900Block06976_07008 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06976 screenA606900Boundary07008 screenA606900Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 6976 screenA606900Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07008_07040 : List CellEndpoint := [
  ⟨3944161,4200137⟩,
  ⟨3944093,4200072⟩,
  ⟨3944024,4200008⟩,
  ⟨3943956,4199943⟩,
  ⟨3943887,4199879⟩,
  ⟨3943819,4199814⟩,
  ⟨3943751,4199750⟩,
  ⟨3943682,4199685⟩,
  ⟨3943614,4199620⟩,
  ⟨3943545,4199556⟩,
  ⟨3943477,4199491⟩,
  ⟨3943408,4199427⟩,
  ⟨3943340,4199362⟩,
  ⟨3943272,4199298⟩,
  ⟨3943203,4199233⟩,
  ⟨3943135,4199169⟩,
  ⟨3943067,4199104⟩,
  ⟨3942998,4199040⟩,
  ⟨3942930,4198975⟩,
  ⟨3942862,4198911⟩,
  ⟨3942793,4198846⟩,
  ⟨3942725,4198782⟩,
  ⟨3942657,4198718⟩,
  ⟨3942588,4198653⟩,
  ⟨3942520,4198589⟩,
  ⟨3942452,4198524⟩,
  ⟨3942383,4198460⟩,
  ⟨3942315,4198396⟩,
  ⟨3942247,4198331⟩,
  ⟨3942179,4198267⟩,
  ⟨3942110,4198202⟩,
  ⟨3942042,4198138⟩
]

theorem screenA606900Block07008_07040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07008 screenA606900Boundary07040 screenA606900Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7008 screenA606900Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07040_07072 : List CellEndpoint := [
  ⟨3941974,4198074⟩,
  ⟨3941906,4198009⟩,
  ⟨3941837,4197945⟩,
  ⟨3941769,4197881⟩,
  ⟨3941701,4197816⟩,
  ⟨3941633,4197752⟩,
  ⟨3941565,4197688⟩,
  ⟨3941496,4197623⟩,
  ⟨3941428,4197559⟩,
  ⟨3941360,4197495⟩,
  ⟨3941292,4197431⟩,
  ⟨3941224,4197366⟩,
  ⟨3941156,4197302⟩,
  ⟨3941088,4197238⟩,
  ⟨3941020,4197174⟩,
  ⟨3940951,4197109⟩,
  ⟨3940883,4197045⟩,
  ⟨3940815,4196981⟩,
  ⟨3940747,4196917⟩,
  ⟨3940679,4196853⟩,
  ⟨3940611,4196788⟩,
  ⟨3940543,4196724⟩,
  ⟨3940475,4196660⟩,
  ⟨3940407,4196596⟩,
  ⟨3940339,4196532⟩,
  ⟨3940271,4196467⟩,
  ⟨3940203,4196403⟩,
  ⟨3940135,4196339⟩,
  ⟨3940067,4196275⟩,
  ⟨3939999,4196211⟩,
  ⟨3939931,4196147⟩,
  ⟨3939863,4196083⟩
]

theorem screenA606900Block07040_07072 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07040 screenA606900Boundary07072 screenA606900Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7040 screenA606900Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07072_07104 : List CellEndpoint := [
  ⟨3939795,4196019⟩,
  ⟨3939727,4195955⟩,
  ⟨3939659,4195891⟩,
  ⟨3939591,4195826⟩,
  ⟨3939523,4195762⟩,
  ⟨3939455,4195698⟩,
  ⟨3939387,4195634⟩,
  ⟨3939320,4195570⟩,
  ⟨3939252,4195506⟩,
  ⟨3939184,4195442⟩,
  ⟨3939116,4195378⟩,
  ⟨3939048,4195314⟩,
  ⟨3938980,4195250⟩,
  ⟨3938912,4195186⟩,
  ⟨3938844,4195122⟩,
  ⟨3938777,4195058⟩,
  ⟨3938709,4194994⟩,
  ⟨3938641,4194930⟩,
  ⟨3938573,4194866⟩,
  ⟨3938505,4194802⟩,
  ⟨3938438,4194739⟩,
  ⟨3938370,4194675⟩,
  ⟨3938302,4194611⟩,
  ⟨3938234,4194547⟩,
  ⟨3938167,4194483⟩,
  ⟨3938099,4194419⟩,
  ⟨3938031,4194355⟩,
  ⟨3937963,4194291⟩,
  ⟨3937896,4194227⟩,
  ⟨3937828,4194164⟩,
  ⟨3937760,4194100⟩,
  ⟨3937693,4194036⟩
]

theorem screenA606900Block07072_07104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07072 screenA606900Boundary07104 screenA606900Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7072 screenA606900Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07104_07136 : List CellEndpoint := [
  ⟨3937625,4193972⟩,
  ⟨3937557,4193908⟩,
  ⟨3937490,4193844⟩,
  ⟨3937422,4193781⟩,
  ⟨3937354,4193717⟩,
  ⟨3937287,4193653⟩,
  ⟨3937219,4193589⟩,
  ⟨3937151,4193525⟩,
  ⟨3937084,4193462⟩,
  ⟨3937016,4193398⟩,
  ⟨3936948,4193334⟩,
  ⟨3936881,4193270⟩,
  ⟨3936813,4193207⟩,
  ⟨3936746,4193143⟩,
  ⟨3936678,4193079⟩,
  ⟨3936611,4193016⟩,
  ⟨3936543,4192952⟩,
  ⟨3936476,4192888⟩,
  ⟨3936408,4192824⟩,
  ⟨3936340,4192761⟩,
  ⟨3936273,4192697⟩,
  ⟨3936205,4192633⟩,
  ⟨3936138,4192570⟩,
  ⟨3936070,4192506⟩,
  ⟨3936003,4192443⟩,
  ⟨3935935,4192379⟩,
  ⟨3935868,4192315⟩,
  ⟨3935801,4192252⟩,
  ⟨3935733,4192188⟩,
  ⟨3935666,4192124⟩,
  ⟨3935598,4192061⟩,
  ⟨3935531,4191997⟩
]

theorem screenA606900Block07104_07136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07104 screenA606900Boundary07136 screenA606900Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7104 screenA606900Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows07136_07168 : List CellEndpoint := [
  ⟨3935463,4191934⟩,
  ⟨3935396,4191870⟩,
  ⟨3935329,4191807⟩,
  ⟨3935261,4191743⟩,
  ⟨3935194,4191680⟩,
  ⟨3935126,4191616⟩,
  ⟨3935059,4191552⟩,
  ⟨3934992,4191489⟩,
  ⟨3934924,4191425⟩,
  ⟨3934857,4191362⟩,
  ⟨3934790,4191298⟩,
  ⟨3934722,4191235⟩,
  ⟨3934655,4191171⟩,
  ⟨3934588,4191108⟩,
  ⟨3934520,4191045⟩,
  ⟨3934453,4190981⟩,
  ⟨3934386,4190918⟩,
  ⟨3934319,4190854⟩,
  ⟨3934251,4190791⟩,
  ⟨3934184,4190727⟩,
  ⟨3934117,4190664⟩,
  ⟨3934049,4190601⟩,
  ⟨3933982,4190537⟩,
  ⟨3933915,4190474⟩,
  ⟨3933848,4190410⟩,
  ⟨3933781,4190347⟩,
  ⟨3933713,4190284⟩,
  ⟨3933646,4190220⟩,
  ⟨3933579,4190157⟩,
  ⟨3933512,4190094⟩,
  ⟨3933445,4190030⟩,
  ⟨3933377,4189967⟩
]

theorem screenA606900Block07136_07168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07136 screenA606900Boundary07168 screenA606900Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 7136 screenA606900Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows06656_06720 : List CellEndpoint := screenA606900Rows06656_06688++screenA606900Rows06688_06720
theorem screenA606900Block06656_06720 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06656 screenA606900Boundary06720 screenA606900Rows06656_06720 :=
  screenA606900Block06656_06688.append screenA606900Block06688_06720

def screenA606900Rows06720_06784 : List CellEndpoint := screenA606900Rows06720_06752++screenA606900Rows06752_06784
theorem screenA606900Block06720_06784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06720 screenA606900Boundary06784 screenA606900Rows06720_06784 :=
  screenA606900Block06720_06752.append screenA606900Block06752_06784

def screenA606900Rows06656_06784 : List CellEndpoint := screenA606900Rows06656_06720++screenA606900Rows06720_06784
theorem screenA606900Block06656_06784 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06656 screenA606900Boundary06784 screenA606900Rows06656_06784 :=
  screenA606900Block06656_06720.append screenA606900Block06720_06784

def screenA606900Rows06784_06848 : List CellEndpoint := screenA606900Rows06784_06816++screenA606900Rows06816_06848
theorem screenA606900Block06784_06848 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06784 screenA606900Boundary06848 screenA606900Rows06784_06848 :=
  screenA606900Block06784_06816.append screenA606900Block06816_06848

def screenA606900Rows06848_06912 : List CellEndpoint := screenA606900Rows06848_06880++screenA606900Rows06880_06912
theorem screenA606900Block06848_06912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06848 screenA606900Boundary06912 screenA606900Rows06848_06912 :=
  screenA606900Block06848_06880.append screenA606900Block06880_06912

def screenA606900Rows06784_06912 : List CellEndpoint := screenA606900Rows06784_06848++screenA606900Rows06848_06912
theorem screenA606900Block06784_06912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06784 screenA606900Boundary06912 screenA606900Rows06784_06912 :=
  screenA606900Block06784_06848.append screenA606900Block06848_06912

def screenA606900Rows06656_06912 : List CellEndpoint := screenA606900Rows06656_06784++screenA606900Rows06784_06912
theorem screenA606900Block06656_06912 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06656 screenA606900Boundary06912 screenA606900Rows06656_06912 :=
  screenA606900Block06656_06784.append screenA606900Block06784_06912

def screenA606900Rows06912_06976 : List CellEndpoint := screenA606900Rows06912_06944++screenA606900Rows06944_06976
theorem screenA606900Block06912_06976 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06912 screenA606900Boundary06976 screenA606900Rows06912_06976 :=
  screenA606900Block06912_06944.append screenA606900Block06944_06976

def screenA606900Rows06976_07040 : List CellEndpoint := screenA606900Rows06976_07008++screenA606900Rows07008_07040
theorem screenA606900Block06976_07040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06976 screenA606900Boundary07040 screenA606900Rows06976_07040 :=
  screenA606900Block06976_07008.append screenA606900Block07008_07040

def screenA606900Rows06912_07040 : List CellEndpoint := screenA606900Rows06912_06976++screenA606900Rows06976_07040
theorem screenA606900Block06912_07040 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06912 screenA606900Boundary07040 screenA606900Rows06912_07040 :=
  screenA606900Block06912_06976.append screenA606900Block06976_07040

def screenA606900Rows07040_07104 : List CellEndpoint := screenA606900Rows07040_07072++screenA606900Rows07072_07104
theorem screenA606900Block07040_07104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07040 screenA606900Boundary07104 screenA606900Rows07040_07104 :=
  screenA606900Block07040_07072.append screenA606900Block07072_07104

def screenA606900Rows07104_07168 : List CellEndpoint := screenA606900Rows07104_07136++screenA606900Rows07136_07168
theorem screenA606900Block07104_07168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07104 screenA606900Boundary07168 screenA606900Rows07104_07168 :=
  screenA606900Block07104_07136.append screenA606900Block07136_07168

def screenA606900Rows07040_07168 : List CellEndpoint := screenA606900Rows07040_07104++screenA606900Rows07104_07168
theorem screenA606900Block07040_07168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary07040 screenA606900Boundary07168 screenA606900Rows07040_07168 :=
  screenA606900Block07040_07104.append screenA606900Block07104_07168

def screenA606900Rows06912_07168 : List CellEndpoint := screenA606900Rows06912_07040++screenA606900Rows07040_07168
theorem screenA606900Block06912_07168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06912 screenA606900Boundary07168 screenA606900Rows06912_07168 :=
  screenA606900Block06912_07040.append screenA606900Block07040_07168

def screenA606900Rows06656_07168 : List CellEndpoint := screenA606900Rows06656_06912++screenA606900Rows06912_07168
theorem screenA606900Block06656_07168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary06656 screenA606900Boundary07168 screenA606900Rows06656_07168 :=
  screenA606900Block06656_06912.append screenA606900Block06912_07168

end V8.RealModel.ScreenGrid
