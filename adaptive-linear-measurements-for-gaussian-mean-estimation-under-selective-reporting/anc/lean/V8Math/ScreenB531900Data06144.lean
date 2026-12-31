import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows06144_06176 : List CellEndpoint := [
  ⟨3975215,4229457⟩,
  ⟨3975138,4229384⟩,
  ⟨3975060,4229310⟩,
  ⟨3974983,4229237⟩,
  ⟨3974905,4229164⟩,
  ⟨3974828,4229091⟩,
  ⟨3974750,4229018⟩,
  ⟨3974673,4228944⟩,
  ⟨3974595,4228871⟩,
  ⟨3974518,4228798⟩,
  ⟨3974440,4228725⟩,
  ⟨3974363,4228652⟩,
  ⟨3974286,4228579⟩,
  ⟨3974208,4228506⟩,
  ⟨3974131,4228432⟩,
  ⟨3974053,4228359⟩,
  ⟨3973976,4228286⟩,
  ⟨3973899,4228213⟩,
  ⟨3973821,4228140⟩,
  ⟨3973744,4228067⟩,
  ⟨3973667,4227994⟩,
  ⟨3973589,4227921⟩,
  ⟨3973512,4227848⟩,
  ⟨3973435,4227775⟩,
  ⟨3973358,4227702⟩,
  ⟨3973280,4227629⟩,
  ⟨3973203,4227556⟩,
  ⟨3973126,4227483⟩,
  ⟨3973049,4227410⟩,
  ⟨3972971,4227337⟩,
  ⟨3972894,4227264⟩,
  ⟨3972817,4227192⟩
]

theorem screenB531900Block06144_06176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary06176 screenB531900Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6144 screenB531900Rows06144_06176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06176_06208 : List CellEndpoint := [
  ⟨3972740,4227119⟩,
  ⟨3972663,4227046⟩,
  ⟨3972586,4226973⟩,
  ⟨3972508,4226900⟩,
  ⟨3972431,4226827⟩,
  ⟨3972354,4226754⟩,
  ⟨3972277,4226682⟩,
  ⟨3972200,4226609⟩,
  ⟨3972123,4226536⟩,
  ⟨3972046,4226463⟩,
  ⟨3971969,4226390⟩,
  ⟨3971892,4226317⟩,
  ⟨3971815,4226245⟩,
  ⟨3971738,4226172⟩,
  ⟨3971661,4226099⟩,
  ⟨3971584,4226026⟩,
  ⟨3971507,4225954⟩,
  ⟨3971430,4225881⟩,
  ⟨3971353,4225808⟩,
  ⟨3971276,4225736⟩,
  ⟨3971199,4225663⟩,
  ⟨3971122,4225590⟩,
  ⟨3971045,4225518⟩,
  ⟨3970968,4225445⟩,
  ⟨3970891,4225372⟩,
  ⟨3970814,4225300⟩,
  ⟨3970737,4225227⟩,
  ⟨3970660,4225154⟩,
  ⟨3970583,4225082⟩,
  ⟨3970506,4225009⟩,
  ⟨3970430,4224937⟩,
  ⟨3970353,4224864⟩
]

theorem screenB531900Block06176_06208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06176 screenB531900Boundary06208 screenB531900Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6176 screenB531900Rows06176_06208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06208_06240 : List CellEndpoint := [
  ⟨3970276,4224792⟩,
  ⟨3970199,4224719⟩,
  ⟨3970122,4224646⟩,
  ⟨3970046,4224574⟩,
  ⟨3969969,4224501⟩,
  ⟨3969892,4224429⟩,
  ⟨3969815,4224356⟩,
  ⟨3969738,4224284⟩,
  ⟨3969662,4224211⟩,
  ⟨3969585,4224139⟩,
  ⟨3969508,4224067⟩,
  ⟨3969432,4223994⟩,
  ⟨3969355,4223922⟩,
  ⟨3969278,4223849⟩,
  ⟨3969202,4223777⟩,
  ⟨3969125,4223704⟩,
  ⟨3969048,4223632⟩,
  ⟨3968972,4223560⟩,
  ⟨3968895,4223487⟩,
  ⟨3968818,4223415⟩,
  ⟨3968742,4223343⟩,
  ⟨3968665,4223270⟩,
  ⟨3968589,4223198⟩,
  ⟨3968512,4223126⟩,
  ⟨3968435,4223053⟩,
  ⟨3968359,4222981⟩,
  ⟨3968282,4222909⟩,
  ⟨3968206,4222836⟩,
  ⟨3968129,4222764⟩,
  ⟨3968053,4222692⟩,
  ⟨3967976,4222620⟩,
  ⟨3967900,4222547⟩
]

theorem screenB531900Block06208_06240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06208 screenB531900Boundary06240 screenB531900Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6208 screenB531900Rows06208_06240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06240_06272 : List CellEndpoint := [
  ⟨3967823,4222475⟩,
  ⟨3967747,4222403⟩,
  ⟨3967670,4222331⟩,
  ⟨3967594,4222259⟩,
  ⟨3967517,4222186⟩,
  ⟨3967441,4222114⟩,
  ⟨3967365,4222042⟩,
  ⟨3967288,4221970⟩,
  ⟨3967212,4221898⟩,
  ⟨3967135,4221826⟩,
  ⟨3967059,4221754⟩,
  ⟨3966983,4221681⟩,
  ⟨3966906,4221609⟩,
  ⟨3966830,4221537⟩,
  ⟨3966754,4221465⟩,
  ⟨3966677,4221393⟩,
  ⟨3966601,4221321⟩,
  ⟨3966525,4221249⟩,
  ⟨3966449,4221177⟩,
  ⟨3966372,4221105⟩,
  ⟨3966296,4221033⟩,
  ⟨3966220,4220961⟩,
  ⟨3966143,4220889⟩,
  ⟨3966067,4220817⟩,
  ⟨3965991,4220745⟩,
  ⟨3965915,4220673⟩,
  ⟨3965839,4220601⟩,
  ⟨3965762,4220529⟩,
  ⟨3965686,4220457⟩,
  ⟨3965610,4220385⟩,
  ⟨3965534,4220313⟩,
  ⟨3965458,4220241⟩
]

theorem screenB531900Block06240_06272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06240 screenB531900Boundary06272 screenB531900Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6240 screenB531900Rows06240_06272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06272_06304 : List CellEndpoint := [
  ⟨3965382,4220170⟩,
  ⟨3965305,4220098⟩,
  ⟨3965229,4220026⟩,
  ⟨3965153,4219954⟩,
  ⟨3965077,4219882⟩,
  ⟨3965001,4219810⟩,
  ⟨3964925,4219738⟩,
  ⟨3964849,4219667⟩,
  ⟨3964773,4219595⟩,
  ⟨3964697,4219523⟩,
  ⟨3964621,4219451⟩,
  ⟨3964545,4219379⟩,
  ⟨3964469,4219308⟩,
  ⟨3964393,4219236⟩,
  ⟨3964317,4219164⟩,
  ⟨3964241,4219092⟩,
  ⟨3964165,4219021⟩,
  ⟨3964089,4218949⟩,
  ⟨3964013,4218877⟩,
  ⟨3963937,4218806⟩,
  ⟨3963861,4218734⟩,
  ⟨3963785,4218662⟩,
  ⟨3963709,4218591⟩,
  ⟨3963633,4218519⟩,
  ⟨3963558,4218447⟩,
  ⟨3963482,4218376⟩,
  ⟨3963406,4218304⟩,
  ⟨3963330,4218232⟩,
  ⟨3963254,4218161⟩,
  ⟨3963178,4218089⟩,
  ⟨3963103,4218018⟩,
  ⟨3963027,4217946⟩
]

theorem screenB531900Block06272_06304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06272 screenB531900Boundary06304 screenB531900Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6272 screenB531900Rows06272_06304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06304_06336 : List CellEndpoint := [
  ⟨3962951,4217874⟩,
  ⟨3962875,4217803⟩,
  ⟨3962799,4217731⟩,
  ⟨3962724,4217660⟩,
  ⟨3962648,4217588⟩,
  ⟨3962572,4217517⟩,
  ⟨3962496,4217445⟩,
  ⟨3962421,4217374⟩,
  ⟨3962345,4217302⟩,
  ⟨3962269,4217231⟩,
  ⟨3962194,4217159⟩,
  ⟨3962118,4217088⟩,
  ⟨3962042,4217017⟩,
  ⟨3961967,4216945⟩,
  ⟨3961891,4216874⟩,
  ⟨3961815,4216802⟩,
  ⟨3961740,4216731⟩,
  ⟨3961664,4216660⟩,
  ⟨3961588,4216588⟩,
  ⟨3961513,4216517⟩,
  ⟨3961437,4216445⟩,
  ⟨3961362,4216374⟩,
  ⟨3961286,4216303⟩,
  ⟨3961211,4216231⟩,
  ⟨3961135,4216160⟩,
  ⟨3961060,4216089⟩,
  ⟨3960984,4216017⟩,
  ⟨3960909,4215946⟩,
  ⟨3960833,4215875⟩,
  ⟨3960758,4215804⟩,
  ⟨3960682,4215732⟩,
  ⟨3960607,4215661⟩
]

theorem screenB531900Block06304_06336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06304 screenB531900Boundary06336 screenB531900Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6304 screenB531900Rows06304_06336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06336_06368 : List CellEndpoint := [
  ⟨3960531,4215590⟩,
  ⟨3960456,4215519⟩,
  ⟨3960380,4215447⟩,
  ⟨3960305,4215376⟩,
  ⟨3960229,4215305⟩,
  ⟨3960154,4215234⟩,
  ⟨3960079,4215163⟩,
  ⟨3960003,4215092⟩,
  ⟨3959928,4215020⟩,
  ⟨3959853,4214949⟩,
  ⟨3959777,4214878⟩,
  ⟨3959702,4214807⟩,
  ⟨3959627,4214736⟩,
  ⟨3959551,4214665⟩,
  ⟨3959476,4214594⟩,
  ⟨3959401,4214523⟩,
  ⟨3959325,4214452⟩,
  ⟨3959250,4214380⟩,
  ⟨3959175,4214309⟩,
  ⟨3959100,4214238⟩,
  ⟨3959024,4214167⟩,
  ⟨3958949,4214096⟩,
  ⟨3958874,4214025⟩,
  ⟨3958799,4213954⟩,
  ⟨3958723,4213883⟩,
  ⟨3958648,4213812⟩,
  ⟨3958573,4213741⟩,
  ⟨3958498,4213670⟩,
  ⟨3958423,4213599⟩,
  ⟨3958348,4213529⟩,
  ⟨3958272,4213458⟩,
  ⟨3958197,4213387⟩
]

theorem screenB531900Block06336_06368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06336 screenB531900Boundary06368 screenB531900Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6336 screenB531900Rows06336_06368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06368_06400 : List CellEndpoint := [
  ⟨3958122,4213316⟩,
  ⟨3958047,4213245⟩,
  ⟨3957972,4213174⟩,
  ⟨3957897,4213103⟩,
  ⟨3957822,4213032⟩,
  ⟨3957747,4212961⟩,
  ⟨3957672,4212890⟩,
  ⟨3957597,4212820⟩,
  ⟨3957521,4212749⟩,
  ⟨3957446,4212678⟩,
  ⟨3957371,4212607⟩,
  ⟨3957296,4212536⟩,
  ⟨3957221,4212466⟩,
  ⟨3957146,4212395⟩,
  ⟨3957071,4212324⟩,
  ⟨3956996,4212253⟩,
  ⟨3956922,4212183⟩,
  ⟨3956847,4212112⟩,
  ⟨3956772,4212041⟩,
  ⟨3956697,4211970⟩,
  ⟨3956622,4211900⟩,
  ⟨3956547,4211829⟩,
  ⟨3956472,4211758⟩,
  ⟨3956397,4211688⟩,
  ⟨3956322,4211617⟩,
  ⟨3956247,4211546⟩,
  ⟨3956173,4211476⟩,
  ⟨3956098,4211405⟩,
  ⟨3956023,4211334⟩,
  ⟨3955948,4211264⟩,
  ⟨3955873,4211193⟩,
  ⟨3955798,4211122⟩
]

theorem screenB531900Block06368_06400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06368 screenB531900Boundary06400 screenB531900Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6368 screenB531900Rows06368_06400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06400_06432 : List CellEndpoint := [
  ⟨3955724,4211052⟩,
  ⟨3955649,4210981⟩,
  ⟨3955574,4210911⟩,
  ⟨3955499,4210840⟩,
  ⟨3955425,4210770⟩,
  ⟨3955350,4210699⟩,
  ⟨3955275,4210629⟩,
  ⟨3955200,4210558⟩,
  ⟨3955126,4210487⟩,
  ⟨3955051,4210417⟩,
  ⟨3954976,4210347⟩,
  ⟨3954902,4210276⟩,
  ⟨3954827,4210206⟩,
  ⟨3954752,4210135⟩,
  ⟨3954678,4210065⟩,
  ⟨3954603,4209994⟩,
  ⟨3954528,4209924⟩,
  ⟨3954454,4209853⟩,
  ⟨3954379,4209783⟩,
  ⟨3954305,4209713⟩,
  ⟨3954230,4209642⟩,
  ⟨3954155,4209572⟩,
  ⟨3954081,4209501⟩,
  ⟨3954006,4209431⟩,
  ⟨3953932,4209361⟩,
  ⟨3953857,4209290⟩,
  ⟨3953783,4209220⟩,
  ⟨3953708,4209150⟩,
  ⟨3953634,4209079⟩,
  ⟨3953559,4209009⟩,
  ⟨3953485,4208939⟩,
  ⟨3953410,4208868⟩
]

theorem screenB531900Block06400_06432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06400 screenB531900Boundary06432 screenB531900Rows06400_06432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6400 screenB531900Rows06400_06432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06432_06464 : List CellEndpoint := [
  ⟨3953336,4208798⟩,
  ⟨3953261,4208728⟩,
  ⟨3953187,4208658⟩,
  ⟨3953112,4208587⟩,
  ⟨3953038,4208517⟩,
  ⟨3952964,4208447⟩,
  ⟨3952889,4208377⟩,
  ⟨3952815,4208307⟩,
  ⟨3952740,4208236⟩,
  ⟨3952666,4208166⟩,
  ⟨3952592,4208096⟩,
  ⟨3952517,4208026⟩,
  ⟨3952443,4207956⟩,
  ⟨3952369,4207886⟩,
  ⟨3952294,4207815⟩,
  ⟨3952220,4207745⟩,
  ⟨3952146,4207675⟩,
  ⟨3952072,4207605⟩,
  ⟨3951997,4207535⟩,
  ⟨3951923,4207465⟩,
  ⟨3951849,4207395⟩,
  ⟨3951774,4207325⟩,
  ⟨3951700,4207255⟩,
  ⟨3951626,4207185⟩,
  ⟨3951552,4207115⟩,
  ⟨3951478,4207045⟩,
  ⟨3951403,4206974⟩,
  ⟨3951329,4206904⟩,
  ⟨3951255,4206834⟩,
  ⟨3951181,4206764⟩,
  ⟨3951107,4206695⟩,
  ⟨3951033,4206625⟩
]

theorem screenB531900Block06432_06464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06432 screenB531900Boundary06464 screenB531900Rows06432_06464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6432 screenB531900Rows06432_06464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06464_06496 : List CellEndpoint := [
  ⟨3950958,4206555⟩,
  ⟨3950884,4206485⟩,
  ⟨3950810,4206415⟩,
  ⟨3950736,4206345⟩,
  ⟨3950662,4206275⟩,
  ⟨3950588,4206205⟩,
  ⟨3950514,4206135⟩,
  ⟨3950440,4206065⟩,
  ⟨3950366,4205995⟩,
  ⟨3950292,4205925⟩,
  ⟨3950218,4205856⟩,
  ⟨3950144,4205786⟩,
  ⟨3950070,4205716⟩,
  ⟨3949996,4205646⟩,
  ⟨3949922,4205576⟩,
  ⟨3949848,4205506⟩,
  ⟨3949774,4205437⟩,
  ⟨3949700,4205367⟩,
  ⟨3949626,4205297⟩,
  ⟨3949552,4205227⟩,
  ⟨3949478,4205157⟩,
  ⟨3949404,4205088⟩,
  ⟨3949330,4205018⟩,
  ⟨3949256,4204948⟩,
  ⟨3949182,4204878⟩,
  ⟨3949108,4204809⟩,
  ⟨3949034,4204739⟩,
  ⟨3948960,4204669⟩,
  ⟨3948887,4204600⟩,
  ⟨3948813,4204530⟩,
  ⟨3948739,4204460⟩,
  ⟨3948665,4204391⟩
]

theorem screenB531900Block06464_06496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06464 screenB531900Boundary06496 screenB531900Rows06464_06496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6464 screenB531900Rows06464_06496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06496_06528 : List CellEndpoint := [
  ⟨3948591,4204321⟩,
  ⟨3948517,4204251⟩,
  ⟨3948444,4204182⟩,
  ⟨3948370,4204112⟩,
  ⟨3948296,4204042⟩,
  ⟨3948222,4203973⟩,
  ⟨3948149,4203903⟩,
  ⟨3948075,4203834⟩,
  ⟨3948001,4203764⟩,
  ⟨3947927,4203695⟩,
  ⟨3947854,4203625⟩,
  ⟨3947780,4203555⟩,
  ⟨3947706,4203486⟩,
  ⟨3947633,4203416⟩,
  ⟨3947559,4203347⟩,
  ⟨3947485,4203277⟩,
  ⟨3947412,4203208⟩,
  ⟨3947338,4203138⟩,
  ⟨3947264,4203069⟩,
  ⟨3947191,4202999⟩,
  ⟨3947117,4202930⟩,
  ⟨3947043,4202861⟩,
  ⟨3946970,4202791⟩,
  ⟨3946896,4202722⟩,
  ⟨3946823,4202652⟩,
  ⟨3946749,4202583⟩,
  ⟨3946675,4202513⟩,
  ⟨3946602,4202444⟩,
  ⟨3946528,4202375⟩,
  ⟨3946455,4202305⟩,
  ⟨3946381,4202236⟩,
  ⟨3946308,4202167⟩
]

theorem screenB531900Block06496_06528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06496 screenB531900Boundary06528 screenB531900Rows06496_06528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6496 screenB531900Rows06496_06528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06528_06560 : List CellEndpoint := [
  ⟨3946234,4202097⟩,
  ⟨3946161,4202028⟩,
  ⟨3946087,4201959⟩,
  ⟨3946014,4201889⟩,
  ⟨3945940,4201820⟩,
  ⟨3945867,4201751⟩,
  ⟨3945794,4201681⟩,
  ⟨3945720,4201612⟩,
  ⟨3945647,4201543⟩,
  ⟨3945573,4201474⟩,
  ⟨3945500,4201404⟩,
  ⟨3945427,4201335⟩,
  ⟨3945353,4201266⟩,
  ⟨3945280,4201197⟩,
  ⟨3945206,4201128⟩,
  ⟨3945133,4201058⟩,
  ⟨3945060,4200989⟩,
  ⟨3944986,4200920⟩,
  ⟨3944913,4200851⟩,
  ⟨3944840,4200782⟩,
  ⟨3944767,4200712⟩,
  ⟨3944693,4200643⟩,
  ⟨3944620,4200574⟩,
  ⟨3944547,4200505⟩,
  ⟨3944473,4200436⟩,
  ⟨3944400,4200367⟩,
  ⟨3944327,4200298⟩,
  ⟨3944254,4200229⟩,
  ⟨3944180,4200160⟩,
  ⟨3944107,4200091⟩,
  ⟨3944034,4200021⟩,
  ⟨3943961,4199952⟩
]

theorem screenB531900Block06528_06560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06528 screenB531900Boundary06560 screenB531900Rows06528_06560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6528 screenB531900Rows06528_06560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06560_06592 : List CellEndpoint := [
  ⟨3943888,4199883⟩,
  ⟨3943815,4199814⟩,
  ⟨3943741,4199745⟩,
  ⟨3943668,4199676⟩,
  ⟨3943595,4199607⟩,
  ⟨3943522,4199538⟩,
  ⟨3943449,4199469⟩,
  ⟨3943376,4199400⟩,
  ⟨3943303,4199331⟩,
  ⟨3943230,4199263⟩,
  ⟨3943156,4199194⟩,
  ⟨3943083,4199125⟩,
  ⟨3943010,4199056⟩,
  ⟨3942937,4198987⟩,
  ⟨3942864,4198918⟩,
  ⟨3942791,4198849⟩,
  ⟨3942718,4198780⟩,
  ⟨3942645,4198711⟩,
  ⟨3942572,4198642⟩,
  ⟨3942499,4198574⟩,
  ⟨3942426,4198505⟩,
  ⟨3942353,4198436⟩,
  ⟨3942280,4198367⟩,
  ⟨3942207,4198298⟩,
  ⟨3942134,4198229⟩,
  ⟨3942061,4198161⟩,
  ⟨3941988,4198092⟩,
  ⟨3941915,4198023⟩,
  ⟨3941843,4197954⟩,
  ⟨3941770,4197885⟩,
  ⟨3941697,4197817⟩,
  ⟨3941624,4197748⟩
]

theorem screenB531900Block06560_06592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06560 screenB531900Boundary06592 screenB531900Rows06560_06592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6560 screenB531900Rows06560_06592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06592_06624 : List CellEndpoint := [
  ⟨3941551,4197679⟩,
  ⟨3941478,4197611⟩,
  ⟨3941405,4197542⟩,
  ⟨3941332,4197473⟩,
  ⟨3941260,4197404⟩,
  ⟨3941187,4197336⟩,
  ⟨3941114,4197267⟩,
  ⟨3941041,4197198⟩,
  ⟨3940968,4197130⟩,
  ⟨3940896,4197061⟩,
  ⟨3940823,4196992⟩,
  ⟨3940750,4196924⟩,
  ⟨3940677,4196855⟩,
  ⟨3940604,4196787⟩,
  ⟨3940532,4196718⟩,
  ⟨3940459,4196649⟩,
  ⟨3940386,4196581⟩,
  ⟨3940314,4196512⟩,
  ⟨3940241,4196444⟩,
  ⟨3940168,4196375⟩,
  ⟨3940096,4196307⟩,
  ⟨3940023,4196238⟩,
  ⟨3939950,4196169⟩,
  ⟨3939878,4196101⟩,
  ⟨3939805,4196032⟩,
  ⟨3939732,4195964⟩,
  ⟨3939660,4195895⟩,
  ⟨3939587,4195827⟩,
  ⟨3939514,4195759⟩,
  ⟨3939442,4195690⟩,
  ⟨3939369,4195622⟩,
  ⟨3939297,4195553⟩
]

theorem screenB531900Block06592_06624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06592 screenB531900Boundary06624 screenB531900Rows06592_06624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6592 screenB531900Rows06592_06624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06624_06656 : List CellEndpoint := [
  ⟨3939224,4195485⟩,
  ⟨3939152,4195416⟩,
  ⟨3939079,4195348⟩,
  ⟨3939007,4195279⟩,
  ⟨3938934,4195211⟩,
  ⟨3938861,4195143⟩,
  ⟨3938789,4195074⟩,
  ⟨3938716,4195006⟩,
  ⟨3938644,4194938⟩,
  ⟨3938572,4194869⟩,
  ⟨3938499,4194801⟩,
  ⟨3938427,4194733⟩,
  ⟨3938354,4194664⟩,
  ⟨3938282,4194596⟩,
  ⟨3938209,4194528⟩,
  ⟨3938137,4194459⟩,
  ⟨3938064,4194391⟩,
  ⟨3937992,4194323⟩,
  ⟨3937920,4194254⟩,
  ⟨3937847,4194186⟩,
  ⟨3937775,4194118⟩,
  ⟨3937703,4194050⟩,
  ⟨3937630,4193982⟩,
  ⟨3937558,4193913⟩,
  ⟨3937486,4193845⟩,
  ⟨3937413,4193777⟩,
  ⟨3937341,4193709⟩,
  ⟨3937269,4193640⟩,
  ⟨3937196,4193572⟩,
  ⟨3937124,4193504⟩,
  ⟨3937052,4193436⟩,
  ⟨3936980,4193368⟩
]

theorem screenB531900Block06624_06656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06624 screenB531900Boundary06656 screenB531900Rows06624_06656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6624 screenB531900Rows06624_06656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06656_06688 : List CellEndpoint := [
  ⟨3936907,4193300⟩,
  ⟨3936835,4193232⟩,
  ⟨3936763,4193163⟩,
  ⟨3936691,4193095⟩,
  ⟨3936618,4193027⟩,
  ⟨3936546,4192959⟩,
  ⟨3936474,4192891⟩,
  ⟨3936402,4192823⟩,
  ⟨3936330,4192755⟩,
  ⟨3936257,4192687⟩,
  ⟨3936185,4192619⟩,
  ⟨3936113,4192551⟩,
  ⟨3936041,4192483⟩,
  ⟨3935969,4192415⟩,
  ⟨3935897,4192347⟩,
  ⟨3935825,4192279⟩,
  ⟨3935753,4192211⟩,
  ⟨3935680,4192143⟩,
  ⟨3935608,4192075⟩,
  ⟨3935536,4192007⟩,
  ⟨3935464,4191939⟩,
  ⟨3935392,4191871⟩,
  ⟨3935320,4191803⟩,
  ⟨3935248,4191735⟩,
  ⟨3935176,4191667⟩,
  ⟨3935104,4191599⟩,
  ⟨3935032,4191531⟩,
  ⟨3934960,4191463⟩,
  ⟨3934888,4191396⟩,
  ⟨3934816,4191328⟩,
  ⟨3934744,4191260⟩,
  ⟨3934672,4191192⟩
]

theorem screenB531900Block06656_06688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06656 screenB531900Boundary06688 screenB531900Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6656 screenB531900Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06688_06720 : List CellEndpoint := [
  ⟨3934600,4191124⟩,
  ⟨3934528,4191056⟩,
  ⟨3934456,4190989⟩,
  ⟨3934384,4190921⟩,
  ⟨3934312,4190853⟩,
  ⟨3934241,4190785⟩,
  ⟨3934169,4190717⟩,
  ⟨3934097,4190650⟩,
  ⟨3934025,4190582⟩,
  ⟨3933953,4190514⟩,
  ⟨3933881,4190446⟩,
  ⟨3933809,4190378⟩,
  ⟨3933737,4190311⟩,
  ⟨3933666,4190243⟩,
  ⟨3933594,4190175⟩,
  ⟨3933522,4190108⟩,
  ⟨3933450,4190040⟩,
  ⟨3933378,4189972⟩,
  ⟨3933307,4189905⟩,
  ⟨3933235,4189837⟩,
  ⟨3933163,4189769⟩,
  ⟨3933091,4189702⟩,
  ⟨3933020,4189634⟩,
  ⟨3932948,4189566⟩,
  ⟨3932876,4189499⟩,
  ⟨3932804,4189431⟩,
  ⟨3932733,4189363⟩,
  ⟨3932661,4189296⟩,
  ⟨3932589,4189228⟩,
  ⟨3932518,4189161⟩,
  ⟨3932446,4189093⟩,
  ⟨3932374,4189026⟩
]

theorem screenB531900Block06688_06720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06688 screenB531900Boundary06720 screenB531900Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6688 screenB531900Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06720_06752 : List CellEndpoint := [
  ⟨3932303,4188958⟩,
  ⟨3932231,4188890⟩,
  ⟨3932159,4188823⟩,
  ⟨3932088,4188755⟩,
  ⟨3932016,4188688⟩,
  ⟨3931944,4188620⟩,
  ⟨3931873,4188553⟩,
  ⟨3931801,4188485⟩,
  ⟨3931730,4188418⟩,
  ⟨3931658,4188350⟩,
  ⟨3931587,4188283⟩,
  ⟨3931515,4188216⟩,
  ⟨3931443,4188148⟩,
  ⟨3931372,4188081⟩,
  ⟨3931300,4188013⟩,
  ⟨3931229,4187946⟩,
  ⟨3931157,4187878⟩,
  ⟨3931086,4187811⟩,
  ⟨3931014,4187744⟩,
  ⟨3930943,4187676⟩,
  ⟨3930871,4187609⟩,
  ⟨3930800,4187541⟩,
  ⟨3930729,4187474⟩,
  ⟨3930657,4187407⟩,
  ⟨3930586,4187339⟩,
  ⟨3930514,4187272⟩,
  ⟨3930443,4187205⟩,
  ⟨3930371,4187137⟩,
  ⟨3930300,4187070⟩,
  ⟨3930229,4187003⟩,
  ⟨3930157,4186936⟩,
  ⟨3930086,4186868⟩
]

theorem screenB531900Block06720_06752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06720 screenB531900Boundary06752 screenB531900Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6720 screenB531900Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06752_06784 : List CellEndpoint := [
  ⟨3930015,4186801⟩,
  ⟨3929943,4186734⟩,
  ⟨3929872,4186667⟩,
  ⟨3929801,4186599⟩,
  ⟨3929729,4186532⟩,
  ⟨3929658,4186465⟩,
  ⟨3929587,4186398⟩,
  ⟨3929515,4186330⟩,
  ⟨3929444,4186263⟩,
  ⟨3929373,4186196⟩,
  ⟨3929302,4186129⟩,
  ⟨3929230,4186062⟩,
  ⟨3929159,4185995⟩,
  ⟨3929088,4185927⟩,
  ⟨3929017,4185860⟩,
  ⟨3928945,4185793⟩,
  ⟨3928874,4185726⟩,
  ⟨3928803,4185659⟩,
  ⟨3928732,4185592⟩,
  ⟨3928661,4185525⟩,
  ⟨3928590,4185458⟩,
  ⟨3928518,4185391⟩,
  ⟨3928447,4185324⟩,
  ⟨3928376,4185256⟩,
  ⟨3928305,4185189⟩,
  ⟨3928234,4185122⟩,
  ⟨3928163,4185055⟩,
  ⟨3928092,4184988⟩,
  ⟨3928021,4184921⟩,
  ⟨3927949,4184854⟩,
  ⟨3927878,4184787⟩,
  ⟨3927807,4184720⟩
]

theorem screenB531900Block06752_06784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06752 screenB531900Boundary06784 screenB531900Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6752 screenB531900Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06784_06816 : List CellEndpoint := [
  ⟨3927736,4184653⟩,
  ⟨3927665,4184586⟩,
  ⟨3927594,4184519⟩,
  ⟨3927523,4184452⟩,
  ⟨3927452,4184386⟩,
  ⟨3927381,4184319⟩,
  ⟨3927310,4184252⟩,
  ⟨3927239,4184185⟩,
  ⟨3927168,4184118⟩,
  ⟨3927097,4184051⟩,
  ⟨3927026,4183984⟩,
  ⟨3926955,4183917⟩,
  ⟨3926884,4183850⟩,
  ⟨3926813,4183783⟩,
  ⟨3926742,4183717⟩,
  ⟨3926671,4183650⟩,
  ⟨3926601,4183583⟩,
  ⟨3926530,4183516⟩,
  ⟨3926459,4183449⟩,
  ⟨3926388,4183382⟩,
  ⟨3926317,4183316⟩,
  ⟨3926246,4183249⟩,
  ⟨3926175,4183182⟩,
  ⟨3926104,4183115⟩,
  ⟨3926034,4183049⟩,
  ⟨3925963,4182982⟩,
  ⟨3925892,4182915⟩,
  ⟨3925821,4182848⟩,
  ⟨3925750,4182782⟩,
  ⟨3925679,4182715⟩,
  ⟨3925609,4182648⟩,
  ⟨3925538,4182581⟩
]

theorem screenB531900Block06784_06816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06784 screenB531900Boundary06816 screenB531900Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6784 screenB531900Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06816_06848 : List CellEndpoint := [
  ⟨3925467,4182515⟩,
  ⟨3925396,4182448⟩,
  ⟨3925326,4182381⟩,
  ⟨3925255,4182315⟩,
  ⟨3925184,4182248⟩,
  ⟨3925113,4182181⟩,
  ⟨3925043,4182115⟩,
  ⟨3924972,4182048⟩,
  ⟨3924901,4181982⟩,
  ⟨3924831,4181915⟩,
  ⟨3924760,4181848⟩,
  ⟨3924689,4181782⟩,
  ⟨3924619,4181715⟩,
  ⟨3924548,4181649⟩,
  ⟨3924477,4181582⟩,
  ⟨3924407,4181515⟩,
  ⟨3924336,4181449⟩,
  ⟨3924265,4181382⟩,
  ⟨3924195,4181316⟩,
  ⟨3924124,4181249⟩,
  ⟨3924054,4181183⟩,
  ⟨3923983,4181116⟩,
  ⟨3923912,4181050⟩,
  ⟨3923842,4180983⟩,
  ⟨3923771,4180917⟩,
  ⟨3923701,4180850⟩,
  ⟨3923630,4180784⟩,
  ⟨3923560,4180717⟩,
  ⟨3923489,4180651⟩,
  ⟨3923419,4180584⟩,
  ⟨3923348,4180518⟩,
  ⟨3923278,4180452⟩
]

theorem screenB531900Block06816_06848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06816 screenB531900Boundary06848 screenB531900Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6816 screenB531900Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06848_06880 : List CellEndpoint := [
  ⟨3923207,4180385⟩,
  ⟨3923137,4180319⟩,
  ⟨3923066,4180252⟩,
  ⟨3922996,4180186⟩,
  ⟨3922925,4180120⟩,
  ⟨3922855,4180053⟩,
  ⟨3922785,4179987⟩,
  ⟨3922714,4179921⟩,
  ⟨3922644,4179854⟩,
  ⟨3922573,4179788⟩,
  ⟨3922503,4179722⟩,
  ⟨3922433,4179655⟩,
  ⟨3922362,4179589⟩,
  ⟨3922292,4179523⟩,
  ⟨3922222,4179456⟩,
  ⟨3922151,4179390⟩,
  ⟨3922081,4179324⟩,
  ⟨3922011,4179258⟩,
  ⟨3921940,4179191⟩,
  ⟨3921870,4179125⟩,
  ⟨3921800,4179059⟩,
  ⟨3921729,4178993⟩,
  ⟨3921659,4178926⟩,
  ⟨3921589,4178860⟩,
  ⟨3921518,4178794⟩,
  ⟨3921448,4178728⟩,
  ⟨3921378,4178662⟩,
  ⟨3921308,4178595⟩,
  ⟨3921238,4178529⟩,
  ⟨3921167,4178463⟩,
  ⟨3921097,4178397⟩,
  ⟨3921027,4178331⟩
]

theorem screenB531900Block06848_06880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06848 screenB531900Boundary06880 screenB531900Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6848 screenB531900Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06880_06912 : List CellEndpoint := [
  ⟨3920957,4178265⟩,
  ⟨3920887,4178198⟩,
  ⟨3920816,4178132⟩,
  ⟨3920746,4178066⟩,
  ⟨3920676,4178000⟩,
  ⟨3920606,4177934⟩,
  ⟨3920536,4177868⟩,
  ⟨3920466,4177802⟩,
  ⟨3920396,4177736⟩,
  ⟨3920325,4177670⟩,
  ⟨3920255,4177604⟩,
  ⟨3920185,4177538⟩,
  ⟨3920115,4177472⟩,
  ⟨3920045,4177406⟩,
  ⟨3919975,4177340⟩,
  ⟨3919905,4177274⟩,
  ⟨3919835,4177208⟩,
  ⟨3919765,4177142⟩,
  ⟨3919695,4177076⟩,
  ⟨3919625,4177010⟩,
  ⟨3919555,4176944⟩,
  ⟨3919485,4176878⟩,
  ⟨3919415,4176812⟩,
  ⟨3919345,4176746⟩,
  ⟨3919275,4176680⟩,
  ⟨3919205,4176614⟩,
  ⟨3919135,4176548⟩,
  ⟨3919065,4176482⟩,
  ⟨3918995,4176416⟩,
  ⟨3918925,4176350⟩,
  ⟨3918855,4176285⟩,
  ⟨3918785,4176219⟩
]

theorem screenB531900Block06880_06912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06880 screenB531900Boundary06912 screenB531900Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6880 screenB531900Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06912_06944 : List CellEndpoint := [
  ⟨3918715,4176153⟩,
  ⟨3918645,4176087⟩,
  ⟨3918576,4176021⟩,
  ⟨3918506,4175955⟩,
  ⟨3918436,4175889⟩,
  ⟨3918366,4175824⟩,
  ⟨3918296,4175758⟩,
  ⟨3918226,4175692⟩,
  ⟨3918156,4175626⟩,
  ⟨3918087,4175560⟩,
  ⟨3918017,4175495⟩,
  ⟨3917947,4175429⟩,
  ⟨3917877,4175363⟩,
  ⟨3917807,4175297⟩,
  ⟨3917738,4175232⟩,
  ⟨3917668,4175166⟩,
  ⟨3917598,4175100⟩,
  ⟨3917528,4175035⟩,
  ⟨3917458,4174969⟩,
  ⟨3917389,4174903⟩,
  ⟨3917319,4174837⟩,
  ⟨3917249,4174772⟩,
  ⟨3917180,4174706⟩,
  ⟨3917110,4174640⟩,
  ⟨3917040,4174575⟩,
  ⟨3916970,4174509⟩,
  ⟨3916901,4174444⟩,
  ⟨3916831,4174378⟩,
  ⟨3916761,4174312⟩,
  ⟨3916692,4174247⟩,
  ⟨3916622,4174181⟩,
  ⟨3916552,4174115⟩
]

theorem screenB531900Block06912_06944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06912 screenB531900Boundary06944 screenB531900Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6912 screenB531900Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06944_06976 : List CellEndpoint := [
  ⟨3916483,4174050⟩,
  ⟨3916413,4173984⟩,
  ⟨3916344,4173919⟩,
  ⟨3916274,4173853⟩,
  ⟨3916204,4173788⟩,
  ⟨3916135,4173722⟩,
  ⟨3916065,4173657⟩,
  ⟨3915996,4173591⟩,
  ⟨3915926,4173525⟩,
  ⟨3915857,4173460⟩,
  ⟨3915787,4173394⟩,
  ⟨3915717,4173329⟩,
  ⟨3915648,4173264⟩,
  ⟨3915578,4173198⟩,
  ⟨3915509,4173133⟩,
  ⟨3915439,4173067⟩,
  ⟨3915370,4173002⟩,
  ⟨3915300,4172936⟩,
  ⟨3915231,4172871⟩,
  ⟨3915162,4172805⟩,
  ⟨3915092,4172740⟩,
  ⟨3915023,4172675⟩,
  ⟨3914953,4172609⟩,
  ⟨3914884,4172544⟩,
  ⟨3914814,4172478⟩,
  ⟨3914745,4172413⟩,
  ⟨3914676,4172348⟩,
  ⟨3914606,4172282⟩,
  ⟨3914537,4172217⟩,
  ⟨3914467,4172152⟩,
  ⟨3914398,4172086⟩,
  ⟨3914329,4172021⟩
]

theorem screenB531900Block06944_06976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06944 screenB531900Boundary06976 screenB531900Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6944 screenB531900Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06976_07008 : List CellEndpoint := [
  ⟨3914259,4171956⟩,
  ⟨3914190,4171890⟩,
  ⟨3914121,4171825⟩,
  ⟨3914051,4171760⟩,
  ⟨3913982,4171694⟩,
  ⟨3913913,4171629⟩,
  ⟨3913843,4171564⟩,
  ⟨3913774,4171499⟩,
  ⟨3913705,4171433⟩,
  ⟨3913636,4171368⟩,
  ⟨3913566,4171303⟩,
  ⟨3913497,4171238⟩,
  ⟨3913428,4171173⟩,
  ⟨3913359,4171107⟩,
  ⟨3913289,4171042⟩,
  ⟨3913220,4170977⟩,
  ⟨3913151,4170912⟩,
  ⟨3913082,4170847⟩,
  ⟨3913013,4170781⟩,
  ⟨3912943,4170716⟩,
  ⟨3912874,4170651⟩,
  ⟨3912805,4170586⟩,
  ⟨3912736,4170521⟩,
  ⟨3912667,4170456⟩,
  ⟨3912598,4170391⟩,
  ⟨3912529,4170325⟩,
  ⟨3912459,4170260⟩,
  ⟨3912390,4170195⟩,
  ⟨3912321,4170130⟩,
  ⟨3912252,4170065⟩,
  ⟨3912183,4170000⟩,
  ⟨3912114,4169935⟩
]

theorem screenB531900Block06976_07008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06976 screenB531900Boundary07008 screenB531900Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 6976 screenB531900Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07008_07040 : List CellEndpoint := [
  ⟨3912045,4169870⟩,
  ⟨3911976,4169805⟩,
  ⟨3911907,4169740⟩,
  ⟨3911838,4169675⟩,
  ⟨3911769,4169610⟩,
  ⟨3911700,4169545⟩,
  ⟨3911631,4169480⟩,
  ⟨3911562,4169415⟩,
  ⟨3911493,4169350⟩,
  ⟨3911424,4169285⟩,
  ⟨3911355,4169220⟩,
  ⟨3911286,4169155⟩,
  ⟨3911217,4169090⟩,
  ⟨3911148,4169025⟩,
  ⟨3911079,4168960⟩,
  ⟨3911010,4168895⟩,
  ⟨3910941,4168830⟩,
  ⟨3910872,4168766⟩,
  ⟨3910803,4168701⟩,
  ⟨3910734,4168636⟩,
  ⟨3910665,4168571⟩,
  ⟨3910596,4168506⟩,
  ⟨3910527,4168441⟩,
  ⟨3910459,4168376⟩,
  ⟨3910390,4168311⟩,
  ⟨3910321,4168247⟩,
  ⟨3910252,4168182⟩,
  ⟨3910183,4168117⟩,
  ⟨3910114,4168052⟩,
  ⟨3910045,4167987⟩,
  ⟨3909977,4167923⟩,
  ⟨3909908,4167858⟩
]

theorem screenB531900Block07008_07040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07008 screenB531900Boundary07040 screenB531900Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7008 screenB531900Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07040_07072 : List CellEndpoint := [
  ⟨3909839,4167793⟩,
  ⟨3909770,4167728⟩,
  ⟨3909701,4167663⟩,
  ⟨3909633,4167599⟩,
  ⟨3909564,4167534⟩,
  ⟨3909495,4167469⟩,
  ⟨3909426,4167404⟩,
  ⟨3909358,4167340⟩,
  ⟨3909289,4167275⟩,
  ⟨3909220,4167210⟩,
  ⟨3909151,4167146⟩,
  ⟨3909083,4167081⟩,
  ⟨3909014,4167016⟩,
  ⟨3908945,4166952⟩,
  ⟨3908877,4166887⟩,
  ⟨3908808,4166822⟩,
  ⟨3908739,4166758⟩,
  ⟨3908671,4166693⟩,
  ⟨3908602,4166628⟩,
  ⟨3908533,4166564⟩,
  ⟨3908465,4166499⟩,
  ⟨3908396,4166434⟩,
  ⟨3908328,4166370⟩,
  ⟨3908259,4166305⟩,
  ⟨3908190,4166241⟩,
  ⟨3908122,4166176⟩,
  ⟨3908053,4166112⟩,
  ⟨3907985,4166047⟩,
  ⟨3907916,4165982⟩,
  ⟨3907848,4165918⟩,
  ⟨3907779,4165853⟩,
  ⟨3907710,4165789⟩
]

theorem screenB531900Block07040_07072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07040 screenB531900Boundary07072 screenB531900Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7040 screenB531900Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07072_07104 : List CellEndpoint := [
  ⟨3907642,4165724⟩,
  ⟨3907573,4165660⟩,
  ⟨3907505,4165595⟩,
  ⟨3907436,4165531⟩,
  ⟨3907368,4165466⟩,
  ⟨3907299,4165402⟩,
  ⟨3907231,4165337⟩,
  ⟨3907162,4165273⟩,
  ⟨3907094,4165209⟩,
  ⟨3907026,4165144⟩,
  ⟨3906957,4165080⟩,
  ⟨3906889,4165015⟩,
  ⟨3906820,4164951⟩,
  ⟨3906752,4164886⟩,
  ⟨3906683,4164822⟩,
  ⟨3906615,4164758⟩,
  ⟨3906547,4164693⟩,
  ⟨3906478,4164629⟩,
  ⟨3906410,4164565⟩,
  ⟨3906342,4164500⟩,
  ⟨3906273,4164436⟩,
  ⟨3906205,4164371⟩,
  ⟨3906136,4164307⟩,
  ⟨3906068,4164243⟩,
  ⟨3906000,4164178⟩,
  ⟨3905931,4164114⟩,
  ⟨3905863,4164050⟩,
  ⟨3905795,4163986⟩,
  ⟨3905727,4163921⟩,
  ⟨3905658,4163857⟩,
  ⟨3905590,4163793⟩,
  ⟨3905522,4163728⟩
]

theorem screenB531900Block07072_07104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07072 screenB531900Boundary07104 screenB531900Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7072 screenB531900Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07104_07136 : List CellEndpoint := [
  ⟨3905453,4163664⟩,
  ⟨3905385,4163600⟩,
  ⟨3905317,4163536⟩,
  ⟨3905249,4163472⟩,
  ⟨3905181,4163407⟩,
  ⟨3905112,4163343⟩,
  ⟨3905044,4163279⟩,
  ⟨3904976,4163215⟩,
  ⟨3904908,4163150⟩,
  ⟨3904840,4163086⟩,
  ⟨3904771,4163022⟩,
  ⟨3904703,4162958⟩,
  ⟨3904635,4162894⟩,
  ⟨3904567,4162830⟩,
  ⟨3904499,4162766⟩,
  ⟨3904431,4162701⟩,
  ⟨3904362,4162637⟩,
  ⟨3904294,4162573⟩,
  ⟨3904226,4162509⟩,
  ⟨3904158,4162445⟩,
  ⟨3904090,4162381⟩,
  ⟨3904022,4162317⟩,
  ⟨3903954,4162253⟩,
  ⟨3903886,4162189⟩,
  ⟨3903818,4162125⟩,
  ⟨3903750,4162061⟩,
  ⟨3903682,4161996⟩,
  ⟨3903614,4161932⟩,
  ⟨3903546,4161868⟩,
  ⟨3903478,4161804⟩,
  ⟨3903410,4161740⟩,
  ⟨3903342,4161676⟩
]

theorem screenB531900Block07104_07136 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07104 screenB531900Boundary07136 screenB531900Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7104 screenB531900Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows07136_07168 : List CellEndpoint := [
  ⟨3903274,4161612⟩,
  ⟨3903206,4161548⟩,
  ⟨3903138,4161484⟩,
  ⟨3903070,4161420⟩,
  ⟨3903002,4161357⟩,
  ⟨3902934,4161293⟩,
  ⟨3902866,4161229⟩,
  ⟨3902798,4161165⟩,
  ⟨3902730,4161101⟩,
  ⟨3902662,4161037⟩,
  ⟨3902594,4160973⟩,
  ⟨3902526,4160909⟩,
  ⟨3902458,4160845⟩,
  ⟨3902390,4160781⟩,
  ⟨3902323,4160717⟩,
  ⟨3902255,4160653⟩,
  ⟨3902187,4160590⟩,
  ⟨3902119,4160526⟩,
  ⟨3902051,4160462⟩,
  ⟨3901983,4160398⟩,
  ⟨3901915,4160334⟩,
  ⟨3901848,4160270⟩,
  ⟨3901780,4160207⟩,
  ⟨3901712,4160143⟩,
  ⟨3901644,4160079⟩,
  ⟨3901576,4160015⟩,
  ⟨3901509,4159951⟩,
  ⟨3901441,4159888⟩,
  ⟨3901373,4159824⟩,
  ⟨3901305,4159760⟩,
  ⟨3901238,4159696⟩,
  ⟨3901170,4159633⟩
]

theorem screenB531900Block07136_07168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07136 screenB531900Boundary07168 screenB531900Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 7136 screenB531900Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows06144_06208 : List CellEndpoint := screenB531900Rows06144_06176++screenB531900Rows06176_06208
theorem screenB531900Block06144_06208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary06208 screenB531900Rows06144_06208 :=
  screenB531900Block06144_06176.append screenB531900Block06176_06208

def screenB531900Rows06208_06272 : List CellEndpoint := screenB531900Rows06208_06240++screenB531900Rows06240_06272
theorem screenB531900Block06208_06272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06208 screenB531900Boundary06272 screenB531900Rows06208_06272 :=
  screenB531900Block06208_06240.append screenB531900Block06240_06272

def screenB531900Rows06144_06272 : List CellEndpoint := screenB531900Rows06144_06208++screenB531900Rows06208_06272
theorem screenB531900Block06144_06272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary06272 screenB531900Rows06144_06272 :=
  screenB531900Block06144_06208.append screenB531900Block06208_06272

def screenB531900Rows06272_06336 : List CellEndpoint := screenB531900Rows06272_06304++screenB531900Rows06304_06336
theorem screenB531900Block06272_06336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06272 screenB531900Boundary06336 screenB531900Rows06272_06336 :=
  screenB531900Block06272_06304.append screenB531900Block06304_06336

def screenB531900Rows06336_06400 : List CellEndpoint := screenB531900Rows06336_06368++screenB531900Rows06368_06400
theorem screenB531900Block06336_06400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06336 screenB531900Boundary06400 screenB531900Rows06336_06400 :=
  screenB531900Block06336_06368.append screenB531900Block06368_06400

def screenB531900Rows06272_06400 : List CellEndpoint := screenB531900Rows06272_06336++screenB531900Rows06336_06400
theorem screenB531900Block06272_06400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06272 screenB531900Boundary06400 screenB531900Rows06272_06400 :=
  screenB531900Block06272_06336.append screenB531900Block06336_06400

def screenB531900Rows06144_06400 : List CellEndpoint := screenB531900Rows06144_06272++screenB531900Rows06272_06400
theorem screenB531900Block06144_06400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary06400 screenB531900Rows06144_06400 :=
  screenB531900Block06144_06272.append screenB531900Block06272_06400

def screenB531900Rows06400_06464 : List CellEndpoint := screenB531900Rows06400_06432++screenB531900Rows06432_06464
theorem screenB531900Block06400_06464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06400 screenB531900Boundary06464 screenB531900Rows06400_06464 :=
  screenB531900Block06400_06432.append screenB531900Block06432_06464

def screenB531900Rows06464_06528 : List CellEndpoint := screenB531900Rows06464_06496++screenB531900Rows06496_06528
theorem screenB531900Block06464_06528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06464 screenB531900Boundary06528 screenB531900Rows06464_06528 :=
  screenB531900Block06464_06496.append screenB531900Block06496_06528

def screenB531900Rows06400_06528 : List CellEndpoint := screenB531900Rows06400_06464++screenB531900Rows06464_06528
theorem screenB531900Block06400_06528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06400 screenB531900Boundary06528 screenB531900Rows06400_06528 :=
  screenB531900Block06400_06464.append screenB531900Block06464_06528

def screenB531900Rows06528_06592 : List CellEndpoint := screenB531900Rows06528_06560++screenB531900Rows06560_06592
theorem screenB531900Block06528_06592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06528 screenB531900Boundary06592 screenB531900Rows06528_06592 :=
  screenB531900Block06528_06560.append screenB531900Block06560_06592

def screenB531900Rows06592_06656 : List CellEndpoint := screenB531900Rows06592_06624++screenB531900Rows06624_06656
theorem screenB531900Block06592_06656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06592 screenB531900Boundary06656 screenB531900Rows06592_06656 :=
  screenB531900Block06592_06624.append screenB531900Block06624_06656

def screenB531900Rows06528_06656 : List CellEndpoint := screenB531900Rows06528_06592++screenB531900Rows06592_06656
theorem screenB531900Block06528_06656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06528 screenB531900Boundary06656 screenB531900Rows06528_06656 :=
  screenB531900Block06528_06592.append screenB531900Block06592_06656

def screenB531900Rows06400_06656 : List CellEndpoint := screenB531900Rows06400_06528++screenB531900Rows06528_06656
theorem screenB531900Block06400_06656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06400 screenB531900Boundary06656 screenB531900Rows06400_06656 :=
  screenB531900Block06400_06528.append screenB531900Block06528_06656

def screenB531900Rows06144_06656 : List CellEndpoint := screenB531900Rows06144_06400++screenB531900Rows06400_06656
theorem screenB531900Block06144_06656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary06656 screenB531900Rows06144_06656 :=
  screenB531900Block06144_06400.append screenB531900Block06400_06656

def screenB531900Rows06656_06720 : List CellEndpoint := screenB531900Rows06656_06688++screenB531900Rows06688_06720
theorem screenB531900Block06656_06720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06656 screenB531900Boundary06720 screenB531900Rows06656_06720 :=
  screenB531900Block06656_06688.append screenB531900Block06688_06720

def screenB531900Rows06720_06784 : List CellEndpoint := screenB531900Rows06720_06752++screenB531900Rows06752_06784
theorem screenB531900Block06720_06784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06720 screenB531900Boundary06784 screenB531900Rows06720_06784 :=
  screenB531900Block06720_06752.append screenB531900Block06752_06784

def screenB531900Rows06656_06784 : List CellEndpoint := screenB531900Rows06656_06720++screenB531900Rows06720_06784
theorem screenB531900Block06656_06784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06656 screenB531900Boundary06784 screenB531900Rows06656_06784 :=
  screenB531900Block06656_06720.append screenB531900Block06720_06784

def screenB531900Rows06784_06848 : List CellEndpoint := screenB531900Rows06784_06816++screenB531900Rows06816_06848
theorem screenB531900Block06784_06848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06784 screenB531900Boundary06848 screenB531900Rows06784_06848 :=
  screenB531900Block06784_06816.append screenB531900Block06816_06848

def screenB531900Rows06848_06912 : List CellEndpoint := screenB531900Rows06848_06880++screenB531900Rows06880_06912
theorem screenB531900Block06848_06912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06848 screenB531900Boundary06912 screenB531900Rows06848_06912 :=
  screenB531900Block06848_06880.append screenB531900Block06880_06912

def screenB531900Rows06784_06912 : List CellEndpoint := screenB531900Rows06784_06848++screenB531900Rows06848_06912
theorem screenB531900Block06784_06912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06784 screenB531900Boundary06912 screenB531900Rows06784_06912 :=
  screenB531900Block06784_06848.append screenB531900Block06848_06912

def screenB531900Rows06656_06912 : List CellEndpoint := screenB531900Rows06656_06784++screenB531900Rows06784_06912
theorem screenB531900Block06656_06912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06656 screenB531900Boundary06912 screenB531900Rows06656_06912 :=
  screenB531900Block06656_06784.append screenB531900Block06784_06912

def screenB531900Rows06912_06976 : List CellEndpoint := screenB531900Rows06912_06944++screenB531900Rows06944_06976
theorem screenB531900Block06912_06976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06912 screenB531900Boundary06976 screenB531900Rows06912_06976 :=
  screenB531900Block06912_06944.append screenB531900Block06944_06976

def screenB531900Rows06976_07040 : List CellEndpoint := screenB531900Rows06976_07008++screenB531900Rows07008_07040
theorem screenB531900Block06976_07040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06976 screenB531900Boundary07040 screenB531900Rows06976_07040 :=
  screenB531900Block06976_07008.append screenB531900Block07008_07040

def screenB531900Rows06912_07040 : List CellEndpoint := screenB531900Rows06912_06976++screenB531900Rows06976_07040
theorem screenB531900Block06912_07040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06912 screenB531900Boundary07040 screenB531900Rows06912_07040 :=
  screenB531900Block06912_06976.append screenB531900Block06976_07040

def screenB531900Rows07040_07104 : List CellEndpoint := screenB531900Rows07040_07072++screenB531900Rows07072_07104
theorem screenB531900Block07040_07104 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07040 screenB531900Boundary07104 screenB531900Rows07040_07104 :=
  screenB531900Block07040_07072.append screenB531900Block07072_07104

def screenB531900Rows07104_07168 : List CellEndpoint := screenB531900Rows07104_07136++screenB531900Rows07136_07168
theorem screenB531900Block07104_07168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07104 screenB531900Boundary07168 screenB531900Rows07104_07168 :=
  screenB531900Block07104_07136.append screenB531900Block07136_07168

def screenB531900Rows07040_07168 : List CellEndpoint := screenB531900Rows07040_07104++screenB531900Rows07104_07168
theorem screenB531900Block07040_07168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary07040 screenB531900Boundary07168 screenB531900Rows07040_07168 :=
  screenB531900Block07040_07104.append screenB531900Block07104_07168

def screenB531900Rows06912_07168 : List CellEndpoint := screenB531900Rows06912_07040++screenB531900Rows07040_07168
theorem screenB531900Block06912_07168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06912 screenB531900Boundary07168 screenB531900Rows06912_07168 :=
  screenB531900Block06912_07040.append screenB531900Block07040_07168

def screenB531900Rows06656_07168 : List CellEndpoint := screenB531900Rows06656_06912++screenB531900Rows06912_07168
theorem screenB531900Block06656_07168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06656 screenB531900Boundary07168 screenB531900Rows06656_07168 :=
  screenB531900Block06656_06912.append screenB531900Block06912_07168

def screenB531900Rows06144_07168 : List CellEndpoint := screenB531900Rows06144_06656++screenB531900Rows06656_07168
theorem screenB531900Block06144_07168 : GridCertificateBlock screenB531900Parameters screenB531900Boundary06144 screenB531900Boundary07168 screenB531900Rows06144_07168 :=
  screenB531900Block06144_06656.append screenB531900Block06656_07168

end V8.RealModel.ScreenGrid
