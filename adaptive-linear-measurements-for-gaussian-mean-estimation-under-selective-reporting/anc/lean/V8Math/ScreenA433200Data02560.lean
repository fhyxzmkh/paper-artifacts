import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows02560_02592 : List CellEndpoint := [
  ⟨4326118,4562507⟩,
  ⟨4325946,4562343⟩,
  ⟨4325774,4562179⟩,
  ⟨4325602,4562016⟩,
  ⟨4325430,4561852⟩,
  ⟨4325258,4561688⟩,
  ⟨4325086,4561524⟩,
  ⟨4324914,4561361⟩,
  ⟨4324743,4561197⟩,
  ⟨4324571,4561034⟩,
  ⟨4324400,4560870⟩,
  ⟨4324228,4560707⟩,
  ⟨4324057,4560544⟩,
  ⟨4323885,4560380⟩,
  ⟨4323714,4560217⟩,
  ⟨4323543,4560054⟩,
  ⟨4323372,4559891⟩,
  ⟨4323201,4559728⟩,
  ⟨4323029,4559565⟩,
  ⟨4322859,4559402⟩,
  ⟨4322688,4559239⟩,
  ⟨4322517,4559077⟩,
  ⟨4322346,4558914⟩,
  ⟨4322175,4558751⟩,
  ⟨4322004,4558589⟩,
  ⟨4321834,4558426⟩,
  ⟨4321663,4558264⟩,
  ⟨4321493,4558101⟩,
  ⟨4321322,4557939⟩,
  ⟨4321152,4557776⟩,
  ⟨4320982,4557614⟩,
  ⟨4320811,4557452⟩
]

theorem screenA433200Block02560_02592 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02560 screenA433200Boundary02592 screenA433200Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2560 screenA433200Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02592_02624 : List CellEndpoint := [
  ⟨4320641,4557290⟩,
  ⟨4320471,4557128⟩,
  ⟨4320301,4556966⟩,
  ⟨4320131,4556804⟩,
  ⟨4319961,4556642⟩,
  ⟨4319791,4556480⟩,
  ⟨4319621,4556318⟩,
  ⟨4319451,4556156⟩,
  ⟨4319281,4555995⟩,
  ⟨4319112,4555833⟩,
  ⟨4318942,4555671⟩,
  ⟨4318773,4555510⟩,
  ⟨4318603,4555348⟩,
  ⟨4318434,4555187⟩,
  ⟨4318264,4555026⟩,
  ⟨4318095,4554864⟩,
  ⟨4317926,4554703⟩,
  ⟨4317756,4554542⟩,
  ⟨4317587,4554381⟩,
  ⟨4317418,4554220⟩,
  ⟨4317249,4554059⟩,
  ⟨4317080,4553898⟩,
  ⟨4316911,4553737⟩,
  ⟨4316742,4553576⟩,
  ⟨4316574,4553415⟩,
  ⟨4316405,4553255⟩,
  ⟨4316236,4553094⟩,
  ⟨4316068,4552933⟩,
  ⟨4315899,4552773⟩,
  ⟨4315731,4552612⟩,
  ⟨4315562,4552452⟩,
  ⟨4315394,4552291⟩
]

theorem screenA433200Block02592_02624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02592 screenA433200Boundary02624 screenA433200Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2592 screenA433200Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02624_02656 : List CellEndpoint := [
  ⟨4315225,4552131⟩,
  ⟨4315057,4551971⟩,
  ⟨4314889,4551810⟩,
  ⟨4314721,4551650⟩,
  ⟨4314553,4551490⟩,
  ⟨4314385,4551330⟩,
  ⟨4314217,4551170⟩,
  ⟨4314049,4551010⟩,
  ⟨4313881,4550850⟩,
  ⟨4313713,4550690⟩,
  ⟨4313545,4550531⟩,
  ⟨4313378,4550371⟩,
  ⟨4313210,4550211⟩,
  ⟨4313042,4550052⟩,
  ⟨4312875,4549892⟩,
  ⟨4312707,4549733⟩,
  ⟨4312540,4549573⟩,
  ⟨4312373,4549414⟩,
  ⟨4312205,4549254⟩,
  ⟨4312038,4549095⟩,
  ⟨4311871,4548936⟩,
  ⟨4311704,4548777⟩,
  ⟨4311537,4548618⟩,
  ⟨4311370,4548458⟩,
  ⟨4311203,4548299⟩,
  ⟨4311036,4548141⟩,
  ⟨4310869,4547982⟩,
  ⟨4310702,4547823⟩,
  ⟨4310535,4547664⟩,
  ⟨4310369,4547505⟩,
  ⟨4310202,4547347⟩,
  ⟨4310036,4547188⟩
]

theorem screenA433200Block02624_02656 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02624 screenA433200Boundary02656 screenA433200Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2624 screenA433200Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02656_02688 : List CellEndpoint := [
  ⟨4309869,4547029⟩,
  ⟨4309703,4546871⟩,
  ⟨4309536,4546712⟩,
  ⟨4309370,4546554⟩,
  ⟨4309204,4546396⟩,
  ⟨4309038,4546237⟩,
  ⟨4308871,4546079⟩,
  ⟨4308705,4545921⟩,
  ⟨4308539,4545763⟩,
  ⟨4308373,4545605⟩,
  ⟨4308207,4545447⟩,
  ⟨4308041,4545289⟩,
  ⟨4307876,4545131⟩,
  ⟨4307710,4544973⟩,
  ⟨4307544,4544815⟩,
  ⟨4307379,4544657⟩,
  ⟨4307213,4544500⟩,
  ⟨4307047,4544342⟩,
  ⟨4306882,4544184⟩,
  ⟨4306716,4544027⟩,
  ⟨4306551,4543869⟩,
  ⟨4306386,4543712⟩,
  ⟨4306221,4543555⟩,
  ⟨4306055,4543397⟩,
  ⟨4305890,4543240⟩,
  ⟨4305725,4543083⟩,
  ⟨4305560,4542926⟩,
  ⟨4305395,4542768⟩,
  ⟨4305230,4542611⟩,
  ⟨4305065,4542454⟩,
  ⟨4304901,4542297⟩,
  ⟨4304736,4542141⟩
]

theorem screenA433200Block02656_02688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02656 screenA433200Boundary02688 screenA433200Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2656 screenA433200Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02688_02720 : List CellEndpoint := [
  ⟨4304571,4541984⟩,
  ⟨4304406,4541827⟩,
  ⟨4304242,4541670⟩,
  ⟨4304077,4541513⟩,
  ⟨4303913,4541357⟩,
  ⟨4303748,4541200⟩,
  ⟨4303584,4541044⟩,
  ⟨4303420,4540887⟩,
  ⟨4303256,4540731⟩,
  ⟨4303091,4540574⟩,
  ⟨4302927,4540418⟩,
  ⟨4302763,4540262⟩,
  ⟨4302599,4540106⟩,
  ⟨4302435,4539950⟩,
  ⟨4302271,4539793⟩,
  ⟨4302107,4539637⟩,
  ⟨4301943,4539481⟩,
  ⟨4301780,4539325⟩,
  ⟨4301616,4539170⟩,
  ⟨4301452,4539014⟩,
  ⟨4301289,4538858⟩,
  ⟨4301125,4538702⟩,
  ⟨4300962,4538547⟩,
  ⟨4300798,4538391⟩,
  ⟨4300635,4538235⟩,
  ⟨4300472,4538080⟩,
  ⟨4300308,4537924⟩,
  ⟨4300145,4537769⟩,
  ⟨4299982,4537614⟩,
  ⟨4299819,4537458⟩,
  ⟨4299656,4537303⟩,
  ⟨4299493,4537148⟩
]

theorem screenA433200Block02688_02720 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02688 screenA433200Boundary02720 screenA433200Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2688 screenA433200Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02720_02752 : List CellEndpoint := [
  ⟨4299330,4536993⟩,
  ⟨4299167,4536838⟩,
  ⟨4299004,4536682⟩,
  ⟨4298841,4536527⟩,
  ⟨4298679,4536373⟩,
  ⟨4298516,4536218⟩,
  ⟨4298353,4536063⟩,
  ⟨4298191,4535908⟩,
  ⟨4298028,4535753⟩,
  ⟨4297866,4535599⟩,
  ⟨4297703,4535444⟩,
  ⟨4297541,4535289⟩,
  ⟨4297379,4535135⟩,
  ⟨4297217,4534980⟩,
  ⟨4297054,4534826⟩,
  ⟨4296892,4534672⟩,
  ⟨4296730,4534517⟩,
  ⟨4296568,4534363⟩,
  ⟨4296406,4534209⟩,
  ⟨4296244,4534055⟩,
  ⟨4296082,4533900⟩,
  ⟨4295921,4533746⟩,
  ⟨4295759,4533592⟩,
  ⟨4295597,4533438⟩,
  ⟨4295435,4533284⟩,
  ⟨4295274,4533131⟩,
  ⟨4295112,4532977⟩,
  ⟨4294951,4532823⟩,
  ⟨4294789,4532669⟩,
  ⟨4294628,4532516⟩,
  ⟨4294467,4532362⟩,
  ⟨4294305,4532209⟩
]

theorem screenA433200Block02720_02752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02720 screenA433200Boundary02752 screenA433200Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2720 screenA433200Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02752_02784 : List CellEndpoint := [
  ⟨4294144,4532055⟩,
  ⟨4293983,4531902⟩,
  ⟨4293822,4531748⟩,
  ⟨4293661,4531595⟩,
  ⟨4293500,4531442⟩,
  ⟨4293339,4531288⟩,
  ⟨4293178,4531135⟩,
  ⟨4293017,4530982⟩,
  ⟨4292856,4530829⟩,
  ⟨4292696,4530676⟩,
  ⟨4292535,4530523⟩,
  ⟨4292374,4530370⟩,
  ⟨4292214,4530217⟩,
  ⟨4292053,4530064⟩,
  ⟨4291893,4529911⟩,
  ⟨4291732,4529759⟩,
  ⟨4291572,4529606⟩,
  ⟨4291411,4529453⟩,
  ⟨4291251,4529301⟩,
  ⟨4291091,4529148⟩,
  ⟨4290931,4528996⟩,
  ⟨4290771,4528843⟩,
  ⟨4290611,4528691⟩,
  ⟨4290451,4528538⟩,
  ⟨4290291,4528386⟩,
  ⟨4290131,4528234⟩,
  ⟨4289971,4528082⟩,
  ⟨4289811,4527930⟩,
  ⟨4289651,4527777⟩,
  ⟨4289492,4527625⟩,
  ⟨4289332,4527473⟩,
  ⟨4289172,4527321⟩
]

theorem screenA433200Block02752_02784 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02752 screenA433200Boundary02784 screenA433200Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2752 screenA433200Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02784_02816 : List CellEndpoint := [
  ⟨4289013,4527170⟩,
  ⟨4288853,4527018⟩,
  ⟨4288694,4526866⟩,
  ⟨4288534,4526714⟩,
  ⟨4288375,4526563⟩,
  ⟨4288216,4526411⟩,
  ⟨4288057,4526259⟩,
  ⟨4287897,4526108⟩,
  ⟨4287738,4525956⟩,
  ⟨4287579,4525805⟩,
  ⟨4287420,4525653⟩,
  ⟨4287261,4525502⟩,
  ⟨4287102,4525351⟩,
  ⟨4286943,4525200⟩,
  ⟨4286785,4525048⟩,
  ⟨4286626,4524897⟩,
  ⟨4286467,4524746⟩,
  ⟨4286308,4524595⟩,
  ⟨4286150,4524444⟩,
  ⟨4285991,4524293⟩,
  ⟨4285833,4524142⟩,
  ⟨4285674,4523991⟩,
  ⟨4285516,4523841⟩,
  ⟨4285357,4523690⟩,
  ⟨4285199,4523539⟩,
  ⟨4285041,4523388⟩,
  ⟨4284883,4523238⟩,
  ⟨4284725,4523087⟩,
  ⟨4284566,4522937⟩,
  ⟨4284408,4522786⟩,
  ⟨4284250,4522636⟩,
  ⟨4284092,4522486⟩
]

theorem screenA433200Block02784_02816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02784 screenA433200Boundary02816 screenA433200Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2784 screenA433200Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02816_02848 : List CellEndpoint := [
  ⟨4283935,4522335⟩,
  ⟨4283777,4522185⟩,
  ⟨4283619,4522035⟩,
  ⟨4283461,4521885⟩,
  ⟨4283303,4521734⟩,
  ⟨4283146,4521584⟩,
  ⟨4282988,4521434⟩,
  ⟨4282831,4521284⟩,
  ⟨4282673,4521135⟩,
  ⟨4282516,4520985⟩,
  ⟨4282358,4520835⟩,
  ⟨4282201,4520685⟩,
  ⟨4282044,4520535⟩,
  ⟨4281886,4520386⟩,
  ⟨4281729,4520236⟩,
  ⟨4281572,4520086⟩,
  ⟨4281415,4519937⟩,
  ⟨4281258,4519787⟩,
  ⟨4281101,4519638⟩,
  ⟨4280944,4519489⟩,
  ⟨4280787,4519339⟩,
  ⟨4280630,4519190⟩,
  ⟨4280473,4519041⟩,
  ⟨4280317,4518891⟩,
  ⟨4280160,4518742⟩,
  ⟨4280003,4518593⟩,
  ⟨4279847,4518444⟩,
  ⟨4279690,4518295⟩,
  ⟨4279534,4518146⟩,
  ⟨4279377,4517997⟩,
  ⟨4279221,4517848⟩,
  ⟨4279064,4517700⟩
]

theorem screenA433200Block02816_02848 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02816 screenA433200Boundary02848 screenA433200Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2816 screenA433200Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02848_02880 : List CellEndpoint := [
  ⟨4278908,4517551⟩,
  ⟨4278752,4517402⟩,
  ⟨4278596,4517253⟩,
  ⟨4278440,4517105⟩,
  ⟨4278284,4516956⟩,
  ⟨4278127,4516808⟩,
  ⟨4277971,4516659⟩,
  ⟨4277816,4516511⟩,
  ⟨4277660,4516362⟩,
  ⟨4277504,4516214⟩,
  ⟨4277348,4516066⟩,
  ⟨4277192,4515918⟩,
  ⟨4277036,4515769⟩,
  ⟨4276881,4515621⟩,
  ⟨4276725,4515473⟩,
  ⟨4276570,4515325⟩,
  ⟨4276414,4515177⟩,
  ⟨4276259,4515029⟩,
  ⟨4276103,4514881⟩,
  ⟨4275948,4514733⟩,
  ⟨4275793,4514585⟩,
  ⟨4275637,4514438⟩,
  ⟨4275482,4514290⟩,
  ⟨4275327,4514142⟩,
  ⟨4275172,4513995⟩,
  ⟨4275017,4513847⟩,
  ⟨4274862,4513700⟩,
  ⟨4274707,4513552⟩,
  ⟨4274552,4513405⟩,
  ⟨4274397,4513257⟩,
  ⟨4274242,4513110⟩,
  ⟨4274087,4512963⟩
]

theorem screenA433200Block02848_02880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02848 screenA433200Boundary02880 screenA433200Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2848 screenA433200Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02880_02912 : List CellEndpoint := [
  ⟨4273933,4512815⟩,
  ⟨4273778,4512668⟩,
  ⟨4273623,4512521⟩,
  ⟨4273469,4512374⟩,
  ⟨4273314,4512227⟩,
  ⟨4273160,4512080⟩,
  ⟨4273005,4511933⟩,
  ⟨4272851,4511786⟩,
  ⟨4272697,4511639⟩,
  ⟨4272542,4511492⟩,
  ⟨4272388,4511345⟩,
  ⟨4272234,4511199⟩,
  ⟨4272080,4511052⟩,
  ⟨4271926,4510905⟩,
  ⟨4271772,4510759⟩,
  ⟨4271618,4510612⟩,
  ⟨4271464,4510466⟩,
  ⟨4271310,4510319⟩,
  ⟨4271156,4510173⟩,
  ⟨4271002,4510026⟩,
  ⟨4270848,4509880⟩,
  ⟨4270695,4509734⟩,
  ⟨4270541,4509587⟩,
  ⟨4270387,4509441⟩,
  ⟨4270234,4509295⟩,
  ⟨4270080,4509149⟩,
  ⟨4269927,4509003⟩,
  ⟨4269773,4508857⟩,
  ⟨4269620,4508711⟩,
  ⟨4269467,4508565⟩,
  ⟨4269313,4508419⟩,
  ⟨4269160,4508273⟩
]

theorem screenA433200Block02880_02912 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02880 screenA433200Boundary02912 screenA433200Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2880 screenA433200Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02912_02944 : List CellEndpoint := [
  ⟨4269007,4508128⟩,
  ⟨4268854,4507982⟩,
  ⟨4268701,4507836⟩,
  ⟨4268548,4507691⟩,
  ⟨4268395,4507545⟩,
  ⟨4268242,4507399⟩,
  ⟨4268089,4507254⟩,
  ⟨4267936,4507108⟩,
  ⟨4267783,4506963⟩,
  ⟨4267630,4506818⟩,
  ⟨4267478,4506672⟩,
  ⟨4267325,4506527⟩,
  ⟨4267172,4506382⟩,
  ⟨4267020,4506237⟩,
  ⟨4266867,4506091⟩,
  ⟨4266715,4505946⟩,
  ⟨4266562,4505801⟩,
  ⟨4266410,4505656⟩,
  ⟨4266258,4505511⟩,
  ⟨4266105,4505366⟩,
  ⟨4265953,4505222⟩,
  ⟨4265801,4505077⟩,
  ⟨4265649,4504932⟩,
  ⟨4265497,4504787⟩,
  ⟨4265345,4504643⟩,
  ⟨4265193,4504498⟩,
  ⟨4265041,4504353⟩,
  ⟨4264889,4504209⟩,
  ⟨4264737,4504064⟩,
  ⟨4264585,4503920⟩,
  ⟨4264433,4503775⟩,
  ⟨4264282,4503631⟩
]

theorem screenA433200Block02912_02944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02912 screenA433200Boundary02944 screenA433200Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2912 screenA433200Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02944_02976 : List CellEndpoint := [
  ⟨4264130,4503487⟩,
  ⟨4263978,4503342⟩,
  ⟨4263827,4503198⟩,
  ⟨4263675,4503054⟩,
  ⟨4263524,4502910⟩,
  ⟨4263372,4502766⟩,
  ⟨4263221,4502622⟩,
  ⟨4263070,4502478⟩,
  ⟨4262918,4502334⟩,
  ⟨4262767,4502190⟩,
  ⟨4262616,4502046⟩,
  ⟨4262465,4501902⟩,
  ⟨4262313,4501758⟩,
  ⟨4262162,4501614⟩,
  ⟨4262011,4501471⟩,
  ⟨4261860,4501327⟩,
  ⟨4261709,4501183⟩,
  ⟨4261559,4501040⟩,
  ⟨4261408,4500896⟩,
  ⟨4261257,4500753⟩,
  ⟨4261106,4500609⟩,
  ⟨4260955,4500466⟩,
  ⟨4260805,4500323⟩,
  ⟨4260654,4500179⟩,
  ⟨4260504,4500036⟩,
  ⟨4260353,4499893⟩,
  ⟨4260203,4499750⟩,
  ⟨4260052,4499607⟩,
  ⟨4259902,4499464⟩,
  ⟨4259751,4499321⟩,
  ⟨4259601,4499178⟩,
  ⟨4259451,4499035⟩
]

theorem screenA433200Block02944_02976 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02944 screenA433200Boundary02976 screenA433200Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2944 screenA433200Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02976_03008 : List CellEndpoint := [
  ⟨4259301,4498892⟩,
  ⟨4259151,4498749⟩,
  ⟨4259000,4498606⟩,
  ⟨4258850,4498463⟩,
  ⟨4258700,4498320⟩,
  ⟨4258550,4498178⟩,
  ⟨4258400,4498035⟩,
  ⟨4258251,4497892⟩,
  ⟨4258101,4497750⟩,
  ⟨4257951,4497607⟩,
  ⟨4257801,4497465⟩,
  ⟨4257651,4497323⟩,
  ⟨4257502,4497180⟩,
  ⟨4257352,4497038⟩,
  ⟨4257203,4496895⟩,
  ⟨4257053,4496753⟩,
  ⟨4256904,4496611⟩,
  ⟨4256754,4496469⟩,
  ⟨4256605,4496327⟩,
  ⟨4256455,4496185⟩,
  ⟨4256306,4496043⟩,
  ⟨4256157,4495901⟩,
  ⟨4256008,4495759⟩,
  ⟨4255859,4495617⟩,
  ⟨4255709,4495475⟩,
  ⟨4255560,4495333⟩,
  ⟨4255411,4495191⟩,
  ⟨4255262,4495050⟩,
  ⟨4255113,4494908⟩,
  ⟨4254964,4494766⟩,
  ⟨4254816,4494625⟩,
  ⟨4254667,4494483⟩
]

theorem screenA433200Block02976_03008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02976 screenA433200Boundary03008 screenA433200Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 2976 screenA433200Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03008_03040 : List CellEndpoint := [
  ⟨4254518,4494341⟩,
  ⟨4254369,4494200⟩,
  ⟨4254221,4494059⟩,
  ⟨4254072,4493917⟩,
  ⟨4253923,4493776⟩,
  ⟨4253775,4493635⟩,
  ⟨4253626,4493493⟩,
  ⟨4253478,4493352⟩,
  ⟨4253330,4493211⟩,
  ⟨4253181,4493070⟩,
  ⟨4253033,4492929⟩,
  ⟨4252885,4492788⟩,
  ⟨4252736,4492647⟩,
  ⟨4252588,4492506⟩,
  ⟨4252440,4492365⟩,
  ⟨4252292,4492224⟩,
  ⟨4252144,4492083⟩,
  ⟨4251996,4491942⟩,
  ⟨4251848,4491801⟩,
  ⟨4251700,4491661⟩,
  ⟨4251552,4491520⟩,
  ⟨4251404,4491379⟩,
  ⟨4251257,4491239⟩,
  ⟨4251109,4491098⟩,
  ⟨4250961,4490958⟩,
  ⟨4250814,4490817⟩,
  ⟨4250666,4490677⟩,
  ⟨4250518,4490537⟩,
  ⟨4250371,4490396⟩,
  ⟨4250223,4490256⟩,
  ⟨4250076,4490116⟩,
  ⟨4249929,4489975⟩
]

theorem screenA433200Block03008_03040 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03008 screenA433200Boundary03040 screenA433200Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3008 screenA433200Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows03040_03072 : List CellEndpoint := [
  ⟨4249781,4489835⟩,
  ⟨4249634,4489695⟩,
  ⟨4249487,4489555⟩,
  ⟨4249339,4489415⟩,
  ⟨4249192,4489275⟩,
  ⟨4249045,4489135⟩,
  ⟨4248898,4488995⟩,
  ⟨4248751,4488855⟩,
  ⟨4248604,4488716⟩,
  ⟨4248457,4488576⟩,
  ⟨4248310,4488436⟩,
  ⟨4248163,4488296⟩,
  ⟨4248017,4488157⟩,
  ⟨4247870,4488017⟩,
  ⟨4247723,4487877⟩,
  ⟨4247576,4487738⟩,
  ⟨4247430,4487598⟩,
  ⟨4247283,4487459⟩,
  ⟨4247137,4487320⟩,
  ⟨4246990,4487180⟩,
  ⟨4246844,4487041⟩,
  ⟨4246697,4486902⟩,
  ⟨4246551,4486762⟩,
  ⟨4246404,4486623⟩,
  ⟨4246258,4486484⟩,
  ⟨4246112,4486345⟩,
  ⟨4245966,4486206⟩,
  ⟨4245819,4486067⟩,
  ⟨4245673,4485928⟩,
  ⟨4245527,4485789⟩,
  ⟨4245381,4485650⟩,
  ⟨4245235,4485511⟩
]

theorem screenA433200Block03040_03072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03040 screenA433200Boundary03072 screenA433200Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 3040 screenA433200Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows02560_02624 : List CellEndpoint := screenA433200Rows02560_02592++screenA433200Rows02592_02624
theorem screenA433200Block02560_02624 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02560 screenA433200Boundary02624 screenA433200Rows02560_02624 :=
  screenA433200Block02560_02592.append screenA433200Block02592_02624

def screenA433200Rows02624_02688 : List CellEndpoint := screenA433200Rows02624_02656++screenA433200Rows02656_02688
theorem screenA433200Block02624_02688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02624 screenA433200Boundary02688 screenA433200Rows02624_02688 :=
  screenA433200Block02624_02656.append screenA433200Block02656_02688

def screenA433200Rows02560_02688 : List CellEndpoint := screenA433200Rows02560_02624++screenA433200Rows02624_02688
theorem screenA433200Block02560_02688 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02560 screenA433200Boundary02688 screenA433200Rows02560_02688 :=
  screenA433200Block02560_02624.append screenA433200Block02624_02688

def screenA433200Rows02688_02752 : List CellEndpoint := screenA433200Rows02688_02720++screenA433200Rows02720_02752
theorem screenA433200Block02688_02752 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02688 screenA433200Boundary02752 screenA433200Rows02688_02752 :=
  screenA433200Block02688_02720.append screenA433200Block02720_02752

def screenA433200Rows02752_02816 : List CellEndpoint := screenA433200Rows02752_02784++screenA433200Rows02784_02816
theorem screenA433200Block02752_02816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02752 screenA433200Boundary02816 screenA433200Rows02752_02816 :=
  screenA433200Block02752_02784.append screenA433200Block02784_02816

def screenA433200Rows02688_02816 : List CellEndpoint := screenA433200Rows02688_02752++screenA433200Rows02752_02816
theorem screenA433200Block02688_02816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02688 screenA433200Boundary02816 screenA433200Rows02688_02816 :=
  screenA433200Block02688_02752.append screenA433200Block02752_02816

def screenA433200Rows02560_02816 : List CellEndpoint := screenA433200Rows02560_02688++screenA433200Rows02688_02816
theorem screenA433200Block02560_02816 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02560 screenA433200Boundary02816 screenA433200Rows02560_02816 :=
  screenA433200Block02560_02688.append screenA433200Block02688_02816

def screenA433200Rows02816_02880 : List CellEndpoint := screenA433200Rows02816_02848++screenA433200Rows02848_02880
theorem screenA433200Block02816_02880 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02816 screenA433200Boundary02880 screenA433200Rows02816_02880 :=
  screenA433200Block02816_02848.append screenA433200Block02848_02880

def screenA433200Rows02880_02944 : List CellEndpoint := screenA433200Rows02880_02912++screenA433200Rows02912_02944
theorem screenA433200Block02880_02944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02880 screenA433200Boundary02944 screenA433200Rows02880_02944 :=
  screenA433200Block02880_02912.append screenA433200Block02912_02944

def screenA433200Rows02816_02944 : List CellEndpoint := screenA433200Rows02816_02880++screenA433200Rows02880_02944
theorem screenA433200Block02816_02944 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02816 screenA433200Boundary02944 screenA433200Rows02816_02944 :=
  screenA433200Block02816_02880.append screenA433200Block02880_02944

def screenA433200Rows02944_03008 : List CellEndpoint := screenA433200Rows02944_02976++screenA433200Rows02976_03008
theorem screenA433200Block02944_03008 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02944 screenA433200Boundary03008 screenA433200Rows02944_03008 :=
  screenA433200Block02944_02976.append screenA433200Block02976_03008

def screenA433200Rows03008_03072 : List CellEndpoint := screenA433200Rows03008_03040++screenA433200Rows03040_03072
theorem screenA433200Block03008_03072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary03008 screenA433200Boundary03072 screenA433200Rows03008_03072 :=
  screenA433200Block03008_03040.append screenA433200Block03040_03072

def screenA433200Rows02944_03072 : List CellEndpoint := screenA433200Rows02944_03008++screenA433200Rows03008_03072
theorem screenA433200Block02944_03072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02944 screenA433200Boundary03072 screenA433200Rows02944_03072 :=
  screenA433200Block02944_03008.append screenA433200Block03008_03072

def screenA433200Rows02816_03072 : List CellEndpoint := screenA433200Rows02816_02944++screenA433200Rows02944_03072
theorem screenA433200Block02816_03072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02816 screenA433200Boundary03072 screenA433200Rows02816_03072 :=
  screenA433200Block02816_02944.append screenA433200Block02944_03072

def screenA433200Rows02560_03072 : List CellEndpoint := screenA433200Rows02560_02816++screenA433200Rows02816_03072
theorem screenA433200Block02560_03072 : GridCertificateBlock screenA433200Parameters screenA433200Boundary02560 screenA433200Boundary03072 screenA433200Rows02560_03072 :=
  screenA433200Block02560_02816.append screenA433200Block02816_03072

end V8.RealModel.ScreenGrid
