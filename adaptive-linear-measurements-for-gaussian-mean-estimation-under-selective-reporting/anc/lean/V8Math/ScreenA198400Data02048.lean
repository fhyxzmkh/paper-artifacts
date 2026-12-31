import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows02048_02080 : List CellEndpoint := [
  ⟨4241300,4481839⟩,
  ⟨4241081,4481631⟩,
  ⟨4240863,4481423⟩,
  ⟨4240644,4481214⟩,
  ⟨4240425,4481006⟩,
  ⟨4240206,4480799⟩,
  ⟨4239988,4480591⟩,
  ⟨4239769,4480383⟩,
  ⟨4239551,4480175⟩,
  ⟨4239333,4479968⟩,
  ⟨4239115,4479760⟩,
  ⟨4238897,4479553⟩,
  ⟨4238679,4479345⟩,
  ⟨4238461,4479138⟩,
  ⟨4238243,4478931⟩,
  ⟨4238026,4478724⟩,
  ⟨4237808,4478517⟩,
  ⟨4237591,4478310⟩,
  ⟨4237373,4478104⟩,
  ⟨4237156,4477897⟩,
  ⟨4236939,4477690⟩,
  ⟨4236722,4477484⟩,
  ⟨4236505,4477278⟩,
  ⟨4236288,4477071⟩,
  ⟨4236071,4476865⟩,
  ⟨4235854,4476659⟩,
  ⟨4235638,4476453⟩,
  ⟨4235421,4476247⟩,
  ⟨4235205,4476041⟩,
  ⟨4234988,4475835⟩,
  ⟨4234772,4475630⟩,
  ⟨4234556,4475424⟩
]

theorem screenA198400Block02048_02080 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary02080 screenA198400Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2048 screenA198400Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02080_02112 : List CellEndpoint := [
  ⟨4234340,4475219⟩,
  ⟨4234124,4475013⟩,
  ⟨4233908,4474808⟩,
  ⟨4233692,4474603⟩,
  ⟨4233477,4474398⟩,
  ⟨4233261,4474193⟩,
  ⟨4233046,4473988⟩,
  ⟨4232830,4473783⟩,
  ⟨4232615,4473578⟩,
  ⟨4232400,4473373⟩,
  ⟨4232185,4473169⟩,
  ⟨4231970,4472964⟩,
  ⟨4231755,4472760⟩,
  ⟨4231540,4472556⟩,
  ⟨4231325,4472351⟩,
  ⟨4231111,4472147⟩,
  ⟨4230896,4471943⟩,
  ⟨4230682,4471739⟩,
  ⟨4230467,4471535⟩,
  ⟨4230253,4471332⟩,
  ⟨4230039,4471128⟩,
  ⟨4229825,4470924⟩,
  ⟨4229611,4470721⟩,
  ⟨4229397,4470517⟩,
  ⟨4229183,4470314⟩,
  ⟨4228969,4470111⟩,
  ⟨4228756,4469908⟩,
  ⟨4228542,4469704⟩,
  ⟨4228329,4469501⟩,
  ⟨4228115,4469299⟩,
  ⟨4227902,4469096⟩,
  ⟨4227689,4468893⟩
]

theorem screenA198400Block02080_02112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02080 screenA198400Boundary02112 screenA198400Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2080 screenA198400Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02112_02144 : List CellEndpoint := [
  ⟨4227476,4468690⟩,
  ⟨4227263,4468488⟩,
  ⟨4227050,4468285⟩,
  ⟨4226837,4468083⟩,
  ⟨4226624,4467881⟩,
  ⟨4226412,4467679⟩,
  ⟨4226199,4467476⟩,
  ⟨4225987,4467274⟩,
  ⟨4225774,4467072⟩,
  ⟨4225562,4466871⟩,
  ⟨4225350,4466669⟩,
  ⟨4225138,4466467⟩,
  ⟨4224926,4466266⟩,
  ⟨4224714,4466064⟩,
  ⟨4224502,4465863⟩,
  ⟨4224290,4465661⟩,
  ⟨4224079,4465460⟩,
  ⟨4223867,4465259⟩,
  ⟨4223656,4465058⟩,
  ⟨4223444,4464857⟩,
  ⟨4223233,4464656⟩,
  ⟨4223022,4464455⟩,
  ⟨4222811,4464254⟩,
  ⟨4222600,4464054⟩,
  ⟨4222389,4463853⟩,
  ⟨4222178,4463653⟩,
  ⟨4221967,4463452⟩,
  ⟨4221756,4463252⟩,
  ⟨4221546,4463052⟩,
  ⟨4221335,4462852⟩,
  ⟨4221125,4462652⟩,
  ⟨4220915,4462452⟩
]

theorem screenA198400Block02112_02144 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02112 screenA198400Boundary02144 screenA198400Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2112 screenA198400Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02144_02176 : List CellEndpoint := [
  ⟨4220705,4462252⟩,
  ⟨4220494,4462052⟩,
  ⟨4220284,4461852⟩,
  ⟨4220074,4461653⟩,
  ⟨4219865,4461453⟩,
  ⟨4219655,4461254⟩,
  ⟨4219445,4461054⟩,
  ⟨4219235,4460855⟩,
  ⟨4219026,4460656⟩,
  ⟨4218817,4460457⟩,
  ⟨4218607,4460258⟩,
  ⟨4218398,4460059⟩,
  ⟨4218189,4459860⟩,
  ⟨4217980,4459661⟩,
  ⟨4217771,4459462⟩,
  ⟨4217562,4459264⟩,
  ⟨4217353,4459065⟩,
  ⟨4217144,4458867⟩,
  ⟨4216936,4458668⟩,
  ⟨4216727,4458470⟩,
  ⟨4216519,4458272⟩,
  ⟨4216310,4458074⟩,
  ⟨4216102,4457876⟩,
  ⟨4215894,4457678⟩,
  ⟨4215686,4457480⟩,
  ⟨4215478,4457282⟩,
  ⟨4215270,4457085⟩,
  ⟨4215062,4456887⟩,
  ⟨4214854,4456689⟩,
  ⟨4214646,4456492⟩,
  ⟨4214439,4456295⟩,
  ⟨4214231,4456097⟩
]

theorem screenA198400Block02144_02176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02144 screenA198400Boundary02176 screenA198400Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2144 screenA198400Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02176_02208 : List CellEndpoint := [
  ⟨4214024,4455900⟩,
  ⟨4213817,4455703⟩,
  ⟨4213609,4455506⟩,
  ⟨4213402,4455309⟩,
  ⟨4213195,4455112⟩,
  ⟨4212988,4454915⟩,
  ⟨4212781,4454719⟩,
  ⟨4212574,4454522⟩,
  ⟨4212368,4454326⟩,
  ⟨4212161,4454129⟩,
  ⟨4211954,4453933⟩,
  ⟨4211748,4453736⟩,
  ⟨4211542,4453540⟩,
  ⟨4211335,4453344⟩,
  ⟨4211129,4453148⟩,
  ⟨4210923,4452952⟩,
  ⟨4210717,4452756⟩,
  ⟨4210511,4452560⟩,
  ⟨4210305,4452365⟩,
  ⟨4210099,4452169⟩,
  ⟨4209893,4451974⟩,
  ⟨4209688,4451778⟩,
  ⟨4209482,4451583⟩,
  ⟨4209277,4451387⟩,
  ⟨4209071,4451192⟩,
  ⟨4208866,4450997⟩,
  ⟨4208661,4450802⟩,
  ⟨4208456,4450607⟩,
  ⟨4208251,4450412⟩,
  ⟨4208046,4450217⟩,
  ⟨4207841,4450022⟩,
  ⟨4207636,4449828⟩
]

theorem screenA198400Block02176_02208 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02176 screenA198400Boundary02208 screenA198400Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2176 screenA198400Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02208_02240 : List CellEndpoint := [
  ⟨4207431,4449633⟩,
  ⟨4207227,4449439⟩,
  ⟨4207022,4449244⟩,
  ⟨4206818,4449050⟩,
  ⟨4206613,4448856⟩,
  ⟨4206409,4448661⟩,
  ⟨4206205,4448467⟩,
  ⟨4206001,4448273⟩,
  ⟨4205797,4448079⟩,
  ⟨4205593,4447885⟩,
  ⟨4205389,4447692⟩,
  ⟨4205185,4447498⟩,
  ⟨4204981,4447304⟩,
  ⟨4204778,4447111⟩,
  ⟨4204574,4446917⟩,
  ⟨4204371,4446724⟩,
  ⟨4204167,4446531⟩,
  ⟨4203964,4446337⟩,
  ⟨4203761,4446144⟩,
  ⟨4203558,4445951⟩,
  ⟨4203355,4445758⟩,
  ⟨4203152,4445565⟩,
  ⟨4202949,4445372⟩,
  ⟨4202746,4445180⟩,
  ⟨4202543,4444987⟩,
  ⟨4202341,4444794⟩,
  ⟨4202138,4444602⟩,
  ⟨4201936,4444409⟩,
  ⟨4201733,4444217⟩,
  ⟨4201531,4444025⟩,
  ⟨4201329,4443833⟩,
  ⟨4201127,4443640⟩
]

theorem screenA198400Block02208_02240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02208 screenA198400Boundary02240 screenA198400Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2208 screenA198400Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02240_02272 : List CellEndpoint := [
  ⟨4200925,4443448⟩,
  ⟨4200723,4443256⟩,
  ⟨4200521,4443065⟩,
  ⟨4200319,4442873⟩,
  ⟨4200117,4442681⟩,
  ⟨4199915,4442489⟩,
  ⟨4199714,4442298⟩,
  ⟨4199512,4442106⟩,
  ⟨4199311,4441915⟩,
  ⟨4199110,4441723⟩,
  ⟨4198908,4441532⟩,
  ⟨4198707,4441341⟩,
  ⟨4198506,4441150⟩,
  ⟨4198305,4440959⟩,
  ⟨4198104,4440768⟩,
  ⟨4197903,4440577⟩,
  ⟨4197702,4440386⟩,
  ⟨4197502,4440195⟩,
  ⟨4197301,4440005⟩,
  ⟨4197101,4439814⟩,
  ⟨4196900,4439624⟩,
  ⟨4196700,4439433⟩,
  ⟨4196499,4439243⟩,
  ⟨4196299,4439053⟩,
  ⟨4196099,4438862⟩,
  ⟨4195899,4438672⟩,
  ⟨4195699,4438482⟩,
  ⟨4195499,4438292⟩,
  ⟨4195299,4438102⟩,
  ⟨4195100,4437913⟩,
  ⟨4194900,4437723⟩,
  ⟨4194700,4437533⟩
]

theorem screenA198400Block02240_02272 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02240 screenA198400Boundary02272 screenA198400Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2240 screenA198400Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02272_02304 : List CellEndpoint := [
  ⟨4194501,4437344⟩,
  ⟨4194301,4437154⟩,
  ⟨4194102,4436965⟩,
  ⟨4193903,4436775⟩,
  ⟨4193704,4436586⟩,
  ⟨4193505,4436397⟩,
  ⟨4193306,4436208⟩,
  ⟨4193107,4436019⟩,
  ⟨4192908,4435830⟩,
  ⟨4192709,4435641⟩,
  ⟨4192510,4435452⟩,
  ⟨4192312,4435263⟩,
  ⟨4192113,4435074⟩,
  ⟨4191915,4434886⟩,
  ⟨4191716,4434697⟩,
  ⟨4191518,4434509⟩,
  ⟨4191320,4434321⟩,
  ⟨4191121,4434132⟩,
  ⟨4190923,4433944⟩,
  ⟨4190725,4433756⟩,
  ⟨4190527,4433568⟩,
  ⟨4190330,4433380⟩,
  ⟨4190132,4433192⟩,
  ⟨4189934,4433004⟩,
  ⟨4189736,4432816⟩,
  ⟨4189539,4432628⟩,
  ⟨4189341,4432441⟩,
  ⟨4189144,4432253⟩,
  ⟨4188947,4432066⟩,
  ⟨4188750,4431878⟩,
  ⟨4188552,4431691⟩,
  ⟨4188355,4431504⟩
]

theorem screenA198400Block02272_02304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02272 screenA198400Boundary02304 screenA198400Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2272 screenA198400Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02304_02336 : List CellEndpoint := [
  ⟨4188158,4431317⟩,
  ⟨4187961,4431130⟩,
  ⟨4187765,4430942⟩,
  ⟨4187568,4430756⟩,
  ⟨4187371,4430569⟩,
  ⟨4187174,4430382⟩,
  ⟨4186978,4430195⟩,
  ⟨4186781,4430008⟩,
  ⟨4186585,4429822⟩,
  ⟨4186389,4429635⟩,
  ⟨4186193,4429449⟩,
  ⟨4185996,4429262⟩,
  ⟨4185800,4429076⟩,
  ⟨4185604,4428890⟩,
  ⟨4185408,4428704⟩,
  ⟨4185212,4428518⟩,
  ⟨4185017,4428332⟩,
  ⟨4184821,4428146⟩,
  ⟨4184625,4427960⟩,
  ⟨4184430,4427774⟩,
  ⟨4184234,4427588⟩,
  ⟨4184039,4427403⟩,
  ⟨4183844,4427217⟩,
  ⟨4183648,4427032⟩,
  ⟨4183453,4426846⟩,
  ⟨4183258,4426661⟩,
  ⟨4183063,4426476⟩,
  ⟨4182868,4426290⟩,
  ⟨4182673,4426105⟩,
  ⟨4182479,4425920⟩,
  ⟨4182284,4425735⟩,
  ⟨4182089,4425550⟩
]

theorem screenA198400Block02304_02336 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02304 screenA198400Boundary02336 screenA198400Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2304 screenA198400Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02336_02368 : List CellEndpoint := [
  ⟨4181895,4425365⟩,
  ⟨4181700,4425181⟩,
  ⟨4181506,4424996⟩,
  ⟨4181311,4424811⟩,
  ⟨4181117,4424627⟩,
  ⟨4180923,4424442⟩,
  ⟨4180729,4424258⟩,
  ⟨4180535,4424074⟩,
  ⟨4180341,4423889⟩,
  ⟨4180147,4423705⟩,
  ⟨4179953,4423521⟩,
  ⟨4179759,4423337⟩,
  ⟨4179566,4423153⟩,
  ⟨4179372,4422969⟩,
  ⟨4179178,4422785⟩,
  ⟨4178985,4422601⟩,
  ⟨4178792,4422418⟩,
  ⟨4178598,4422234⟩,
  ⟨4178405,4422050⟩,
  ⟨4178212,4421867⟩,
  ⟨4178019,4421684⟩,
  ⟨4177826,4421500⟩,
  ⟨4177633,4421317⟩,
  ⟨4177440,4421134⟩,
  ⟨4177247,4420951⟩,
  ⟨4177055,4420767⟩,
  ⟨4176862,4420585⟩,
  ⟨4176669,4420402⟩,
  ⟨4176477,4420219⟩,
  ⟨4176284,4420036⟩,
  ⟨4176092,4419853⟩,
  ⟨4175900,4419671⟩
]

theorem screenA198400Block02336_02368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02336 screenA198400Boundary02368 screenA198400Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2336 screenA198400Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02368_02400 : List CellEndpoint := [
  ⟨4175708,4419488⟩,
  ⟨4175516,4419306⟩,
  ⟨4175323,4419123⟩,
  ⟨4175132,4418941⟩,
  ⟨4174940,4418758⟩,
  ⟨4174748,4418576⟩,
  ⟨4174556,4418394⟩,
  ⟨4174364,4418212⟩,
  ⟨4174173,4418030⟩,
  ⟨4173981,4417848⟩,
  ⟨4173790,4417666⟩,
  ⟨4173598,4417484⟩,
  ⟨4173407,4417303⟩,
  ⟨4173216,4417121⟩,
  ⟨4173025,4416939⟩,
  ⟨4172833,4416758⟩,
  ⟨4172642,4416576⟩,
  ⟨4172451,4416395⟩,
  ⟨4172261,4416214⟩,
  ⟨4172070,4416032⟩,
  ⟨4171879,4415851⟩,
  ⟨4171688,4415670⟩,
  ⟨4171498,4415489⟩,
  ⟨4171307,4415308⟩,
  ⟨4171117,4415127⟩,
  ⟨4170926,4414946⟩,
  ⟨4170736,4414766⟩,
  ⟨4170546,4414585⟩,
  ⟨4170356,4414404⟩,
  ⟨4170165,4414224⟩,
  ⟨4169975,4414043⟩,
  ⟨4169785,4413863⟩
]

theorem screenA198400Block02368_02400 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02368 screenA198400Boundary02400 screenA198400Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2368 screenA198400Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02400_02432 : List CellEndpoint := [
  ⟨4169596,4413682⟩,
  ⟨4169406,4413502⟩,
  ⟨4169216,4413322⟩,
  ⟨4169026,4413142⟩,
  ⟨4168837,4412962⟩,
  ⟨4168647,4412782⟩,
  ⟨4168458,4412602⟩,
  ⟨4168268,4412422⟩,
  ⟨4168079,4412242⟩,
  ⟨4167890,4412062⟩,
  ⟨4167701,4411883⟩,
  ⟨4167512,4411703⟩,
  ⟨4167322,4411524⟩,
  ⟨4167134,4411344⟩,
  ⟨4166945,4411165⟩,
  ⟨4166756,4410985⟩,
  ⟨4166567,4410806⟩,
  ⟨4166378,4410627⟩,
  ⟨4166190,4410448⟩,
  ⟨4166001,4410269⟩,
  ⟨4165813,4410090⟩,
  ⟨4165624,4409911⟩,
  ⟨4165436,4409732⟩,
  ⟨4165248,4409553⟩,
  ⟨4165060,4409374⟩,
  ⟨4164871,4409196⟩,
  ⟨4164683,4409017⟩,
  ⟨4164495,4408839⟩,
  ⟨4164307,4408660⟩,
  ⟨4164120,4408482⟩,
  ⟨4163932,4408303⟩,
  ⟨4163744,4408125⟩
]

theorem screenA198400Block02400_02432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02400 screenA198400Boundary02432 screenA198400Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2400 screenA198400Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02432_02464 : List CellEndpoint := [
  ⟨4163556,4407947⟩,
  ⟨4163369,4407769⟩,
  ⟨4163181,4407591⟩,
  ⟨4162994,4407413⟩,
  ⟨4162807,4407235⟩,
  ⟨4162619,4407057⟩,
  ⟨4162432,4406879⟩,
  ⟨4162245,4406701⟩,
  ⟨4162058,4406524⟩,
  ⟨4161871,4406346⟩,
  ⟨4161684,4406169⟩,
  ⟨4161497,4405991⟩,
  ⟨4161310,4405814⟩,
  ⟨4161123,4405636⟩,
  ⟨4160937,4405459⟩,
  ⟨4160750,4405282⟩,
  ⟨4160564,4405105⟩,
  ⟨4160377,4404928⟩,
  ⟨4160191,4404751⟩,
  ⟨4160004,4404574⟩,
  ⟨4159818,4404397⟩,
  ⟨4159632,4404220⟩,
  ⟨4159446,4404043⟩,
  ⟨4159260,4403867⟩,
  ⟨4159074,4403690⟩,
  ⟨4158888,4403514⟩,
  ⟨4158702,4403337⟩,
  ⟨4158516,4403161⟩,
  ⟨4158331,4402984⟩,
  ⟨4158145,4402808⟩,
  ⟨4157959,4402632⟩,
  ⟨4157774,4402456⟩
]

theorem screenA198400Block02432_02464 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02432 screenA198400Boundary02464 screenA198400Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2432 screenA198400Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02464_02496 : List CellEndpoint := [
  ⟨4157588,4402280⟩,
  ⟨4157403,4402104⟩,
  ⟨4157218,4401928⟩,
  ⟨4157033,4401752⟩,
  ⟨4156847,4401576⟩,
  ⟨4156662,4401400⟩,
  ⟨4156477,4401224⟩,
  ⟨4156292,4401049⟩,
  ⟨4156107,4400873⟩,
  ⟨4155922,4400698⟩,
  ⟨4155738,4400522⟩,
  ⟨4155553,4400347⟩,
  ⟨4155368,4400172⟩,
  ⟨4155184,4399996⟩,
  ⟨4154999,4399821⟩,
  ⟨4154815,4399646⟩,
  ⟨4154631,4399471⟩,
  ⟨4154446,4399296⟩,
  ⟨4154262,4399121⟩,
  ⟨4154078,4398946⟩,
  ⟨4153894,4398771⟩,
  ⟨4153710,4398597⟩,
  ⟨4153526,4398422⟩,
  ⟨4153342,4398247⟩,
  ⟨4153158,4398073⟩,
  ⟨4152974,4397898⟩,
  ⟨4152791,4397724⟩,
  ⟨4152607,4397550⟩,
  ⟨4152423,4397375⟩,
  ⟨4152240,4397201⟩,
  ⟨4152056,4397027⟩,
  ⟨4151873,4396853⟩
]

theorem screenA198400Block02464_02496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02464 screenA198400Boundary02496 screenA198400Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2464 screenA198400Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02496_02528 : List CellEndpoint := [
  ⟨4151690,4396679⟩,
  ⟨4151506,4396505⟩,
  ⟨4151323,4396331⟩,
  ⟨4151140,4396157⟩,
  ⟨4150957,4395983⟩,
  ⟨4150774,4395810⟩,
  ⟨4150591,4395636⟩,
  ⟨4150408,4395462⟩,
  ⟨4150226,4395289⟩,
  ⟨4150043,4395115⟩,
  ⟨4149860,4394942⟩,
  ⟨4149678,4394769⟩,
  ⟨4149495,4394595⟩,
  ⟨4149313,4394422⟩,
  ⟨4149130,4394249⟩,
  ⟨4148948,4394076⟩,
  ⟨4148766,4393903⟩,
  ⟨4148584,4393730⟩,
  ⟨4148402,4393557⟩,
  ⟨4148219,4393384⟩,
  ⟨4148037,4393212⟩,
  ⟨4147856,4393039⟩,
  ⟨4147674,4392866⟩,
  ⟨4147492,4392694⟩,
  ⟨4147310,4392521⟩,
  ⟨4147129,4392349⟩,
  ⟨4146947,4392176⟩,
  ⟨4146765,4392004⟩,
  ⟨4146584,4391832⟩,
  ⟨4146402,4391659⟩,
  ⟨4146221,4391487⟩,
  ⟨4146040,4391315⟩
]

theorem screenA198400Block02496_02528 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02496 screenA198400Boundary02528 screenA198400Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2496 screenA198400Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02528_02560 : List CellEndpoint := [
  ⟨4145859,4391143⟩,
  ⟨4145678,4390971⟩,
  ⟨4145496,4390799⟩,
  ⟨4145315,4390627⟩,
  ⟨4145134,4390456⟩,
  ⟨4144954,4390284⟩,
  ⟨4144773,4390112⟩,
  ⟨4144592,4389941⟩,
  ⟨4144411,4389769⟩,
  ⟨4144231,4389598⟩,
  ⟨4144050,4389426⟩,
  ⟨4143870,4389255⟩,
  ⟨4143689,4389084⟩,
  ⟨4143509,4388912⟩,
  ⟨4143328,4388741⟩,
  ⟨4143148,4388570⟩,
  ⟨4142968,4388399⟩,
  ⟨4142788,4388228⟩,
  ⟨4142608,4388057⟩,
  ⟨4142428,4387886⟩,
  ⟨4142248,4387716⟩,
  ⟨4142068,4387545⟩,
  ⟨4141888,4387374⟩,
  ⟨4141708,4387204⟩,
  ⟨4141529,4387033⟩,
  ⟨4141349,4386862⟩,
  ⟨4141170,4386692⟩,
  ⟨4140990,4386522⟩,
  ⟨4140811,4386351⟩,
  ⟨4140631,4386181⟩,
  ⟨4140452,4386011⟩,
  ⟨4140273,4385841⟩
]

theorem screenA198400Block02528_02560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02528 screenA198400Boundary02560 screenA198400Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 2528 screenA198400Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows02048_02112 : List CellEndpoint := screenA198400Rows02048_02080++screenA198400Rows02080_02112
theorem screenA198400Block02048_02112 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary02112 screenA198400Rows02048_02112 :=
  screenA198400Block02048_02080.append screenA198400Block02080_02112

def screenA198400Rows02112_02176 : List CellEndpoint := screenA198400Rows02112_02144++screenA198400Rows02144_02176
theorem screenA198400Block02112_02176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02112 screenA198400Boundary02176 screenA198400Rows02112_02176 :=
  screenA198400Block02112_02144.append screenA198400Block02144_02176

def screenA198400Rows02048_02176 : List CellEndpoint := screenA198400Rows02048_02112++screenA198400Rows02112_02176
theorem screenA198400Block02048_02176 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary02176 screenA198400Rows02048_02176 :=
  screenA198400Block02048_02112.append screenA198400Block02112_02176

def screenA198400Rows02176_02240 : List CellEndpoint := screenA198400Rows02176_02208++screenA198400Rows02208_02240
theorem screenA198400Block02176_02240 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02176 screenA198400Boundary02240 screenA198400Rows02176_02240 :=
  screenA198400Block02176_02208.append screenA198400Block02208_02240

def screenA198400Rows02240_02304 : List CellEndpoint := screenA198400Rows02240_02272++screenA198400Rows02272_02304
theorem screenA198400Block02240_02304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02240 screenA198400Boundary02304 screenA198400Rows02240_02304 :=
  screenA198400Block02240_02272.append screenA198400Block02272_02304

def screenA198400Rows02176_02304 : List CellEndpoint := screenA198400Rows02176_02240++screenA198400Rows02240_02304
theorem screenA198400Block02176_02304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02176 screenA198400Boundary02304 screenA198400Rows02176_02304 :=
  screenA198400Block02176_02240.append screenA198400Block02240_02304

def screenA198400Rows02048_02304 : List CellEndpoint := screenA198400Rows02048_02176++screenA198400Rows02176_02304
theorem screenA198400Block02048_02304 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary02304 screenA198400Rows02048_02304 :=
  screenA198400Block02048_02176.append screenA198400Block02176_02304

def screenA198400Rows02304_02368 : List CellEndpoint := screenA198400Rows02304_02336++screenA198400Rows02336_02368
theorem screenA198400Block02304_02368 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02304 screenA198400Boundary02368 screenA198400Rows02304_02368 :=
  screenA198400Block02304_02336.append screenA198400Block02336_02368

def screenA198400Rows02368_02432 : List CellEndpoint := screenA198400Rows02368_02400++screenA198400Rows02400_02432
theorem screenA198400Block02368_02432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02368 screenA198400Boundary02432 screenA198400Rows02368_02432 :=
  screenA198400Block02368_02400.append screenA198400Block02400_02432

def screenA198400Rows02304_02432 : List CellEndpoint := screenA198400Rows02304_02368++screenA198400Rows02368_02432
theorem screenA198400Block02304_02432 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02304 screenA198400Boundary02432 screenA198400Rows02304_02432 :=
  screenA198400Block02304_02368.append screenA198400Block02368_02432

def screenA198400Rows02432_02496 : List CellEndpoint := screenA198400Rows02432_02464++screenA198400Rows02464_02496
theorem screenA198400Block02432_02496 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02432 screenA198400Boundary02496 screenA198400Rows02432_02496 :=
  screenA198400Block02432_02464.append screenA198400Block02464_02496

def screenA198400Rows02496_02560 : List CellEndpoint := screenA198400Rows02496_02528++screenA198400Rows02528_02560
theorem screenA198400Block02496_02560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02496 screenA198400Boundary02560 screenA198400Rows02496_02560 :=
  screenA198400Block02496_02528.append screenA198400Block02528_02560

def screenA198400Rows02432_02560 : List CellEndpoint := screenA198400Rows02432_02496++screenA198400Rows02496_02560
theorem screenA198400Block02432_02560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02432 screenA198400Boundary02560 screenA198400Rows02432_02560 :=
  screenA198400Block02432_02496.append screenA198400Block02496_02560

def screenA198400Rows02304_02560 : List CellEndpoint := screenA198400Rows02304_02432++screenA198400Rows02432_02560
theorem screenA198400Block02304_02560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02304 screenA198400Boundary02560 screenA198400Rows02304_02560 :=
  screenA198400Block02304_02432.append screenA198400Block02432_02560

def screenA198400Rows02048_02560 : List CellEndpoint := screenA198400Rows02048_02304++screenA198400Rows02304_02560
theorem screenA198400Block02048_02560 : GridCertificateBlock screenA198400Parameters screenA198400Boundary02048 screenA198400Boundary02560 screenA198400Rows02048_02560 :=
  screenA198400Block02048_02304.append screenA198400Block02304_02560

end V8.RealModel.ScreenGrid
