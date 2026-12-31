import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows03072_03104 : List CellEndpoint := [
  ⟨4299621,4537252⟩,
  ⟨4299477,4537115⟩,
  ⟨4299333,4536978⟩,
  ⟨4299189,4536841⟩,
  ⟨4299045,4536703⟩,
  ⟨4298901,4536566⟩,
  ⟨4298757,4536429⟩,
  ⟨4298613,4536292⟩,
  ⟨4298469,4536155⟩,
  ⟨4298325,4536018⟩,
  ⟨4298181,4535881⟩,
  ⟨4298037,4535744⟩,
  ⟨4297894,4535607⟩,
  ⟨4297750,4535470⟩,
  ⟨4297606,4535334⟩,
  ⟨4297463,4535197⟩,
  ⟨4297319,4535060⟩,
  ⟨4297175,4534923⟩,
  ⟨4297032,4534787⟩,
  ⟨4296888,4534650⟩,
  ⟨4296745,4534514⟩,
  ⟨4296602,4534377⟩,
  ⟨4296458,4534241⟩,
  ⟨4296315,4534104⟩,
  ⟨4296172,4533968⟩,
  ⟨4296029,4533832⟩,
  ⟨4295885,4533695⟩,
  ⟨4295742,4533559⟩,
  ⟨4295599,4533423⟩,
  ⟨4295456,4533287⟩,
  ⟨4295313,4533150⟩,
  ⟨4295170,4533014⟩
]

theorem screenB546400Block03072_03104 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03072 screenB546400Boundary03104 screenB546400Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3072 screenB546400Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03104_03136 : List CellEndpoint := [
  ⟨4295027,4532878⟩,
  ⟨4294884,4532742⟩,
  ⟨4294742,4532606⟩,
  ⟨4294599,4532470⟩,
  ⟨4294456,4532334⟩,
  ⟨4294313,4532198⟩,
  ⟨4294171,4532063⟩,
  ⟨4294028,4531927⟩,
  ⟨4293885,4531791⟩,
  ⟨4293743,4531655⟩,
  ⟨4293600,4531520⟩,
  ⟨4293458,4531384⟩,
  ⟨4293316,4531248⟩,
  ⟨4293173,4531113⟩,
  ⟨4293031,4530977⟩,
  ⟨4292889,4530842⟩,
  ⟨4292746,4530706⟩,
  ⟨4292604,4530571⟩,
  ⟨4292462,4530436⟩,
  ⟨4292320,4530300⟩,
  ⟨4292178,4530165⟩,
  ⟨4292036,4530030⟩,
  ⟨4291894,4529895⟩,
  ⟨4291752,4529760⟩,
  ⟨4291610,4529624⟩,
  ⟨4291468,4529489⟩,
  ⟨4291326,4529354⟩,
  ⟨4291184,4529219⟩,
  ⟨4291042,4529084⟩,
  ⟨4290901,4528949⟩,
  ⟨4290759,4528815⟩,
  ⟨4290617,4528680⟩
]

theorem screenB546400Block03104_03136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03104 screenB546400Boundary03136 screenB546400Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3104 screenB546400Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03136_03168 : List CellEndpoint := [
  ⟨4290476,4528545⟩,
  ⟨4290334,4528410⟩,
  ⟨4290193,4528275⟩,
  ⟨4290051,4528141⟩,
  ⟨4289910,4528006⟩,
  ⟨4289768,4527871⟩,
  ⟨4289627,4527737⟩,
  ⟨4289486,4527602⟩,
  ⟨4289344,4527468⟩,
  ⟨4289203,4527333⟩,
  ⟨4289062,4527199⟩,
  ⟨4288921,4527065⟩,
  ⟨4288780,4526930⟩,
  ⟨4288639,4526796⟩,
  ⟨4288498,4526662⟩,
  ⟨4288357,4526528⟩,
  ⟨4288216,4526393⟩,
  ⟨4288075,4526259⟩,
  ⟨4287934,4526125⟩,
  ⟨4287793,4525991⟩,
  ⟨4287652,4525857⟩,
  ⟨4287512,4525723⟩,
  ⟨4287371,4525589⟩,
  ⟨4287230,4525455⟩,
  ⟨4287090,4525321⟩,
  ⟨4286949,4525188⟩,
  ⟨4286809,4525054⟩,
  ⟨4286668,4524920⟩,
  ⟨4286528,4524786⟩,
  ⟨4286387,4524653⟩,
  ⟨4286247,4524519⟩,
  ⟨4286106,4524385⟩
]

theorem screenB546400Block03136_03168 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03136 screenB546400Boundary03168 screenB546400Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3136 screenB546400Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03168_03200 : List CellEndpoint := [
  ⟨4285966,4524252⟩,
  ⟨4285826,4524118⟩,
  ⟨4285686,4523985⟩,
  ⟨4285545,4523851⟩,
  ⟨4285405,4523718⟩,
  ⟨4285265,4523585⟩,
  ⟨4285125,4523451⟩,
  ⟨4284985,4523318⟩,
  ⟨4284845,4523185⟩,
  ⟨4284705,4523052⟩,
  ⟨4284565,4522918⟩,
  ⟨4284425,4522785⟩,
  ⟨4284286,4522652⟩,
  ⟨4284146,4522519⟩,
  ⟨4284006,4522386⟩,
  ⟨4283866,4522253⟩,
  ⟨4283727,4522120⟩,
  ⟨4283587,4521987⟩,
  ⟨4283448,4521854⟩,
  ⟨4283308,4521722⟩,
  ⟨4283169,4521589⟩,
  ⟨4283029,4521456⟩,
  ⟨4282890,4521323⟩,
  ⟨4282750,4521191⟩,
  ⟨4282611,4521058⟩,
  ⟨4282472,4520925⟩,
  ⟨4282332,4520793⟩,
  ⟨4282193,4520660⟩,
  ⟨4282054,4520528⟩,
  ⟨4281915,4520395⟩,
  ⟨4281776,4520263⟩,
  ⟨4281637,4520131⟩
]

theorem screenB546400Block03168_03200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03168 screenB546400Boundary03200 screenB546400Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3168 screenB546400Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03200_03232 : List CellEndpoint := [
  ⟨4281498,4519998⟩,
  ⟨4281359,4519866⟩,
  ⟨4281220,4519734⟩,
  ⟨4281081,4519602⟩,
  ⟨4280942,4519469⟩,
  ⟨4280803,4519337⟩,
  ⟨4280664,4519205⟩,
  ⟨4280525,4519073⟩,
  ⟨4280387,4518941⟩,
  ⟨4280248,4518809⟩,
  ⟨4280109,4518677⟩,
  ⟨4279971,4518545⟩,
  ⟨4279832,4518413⟩,
  ⟨4279694,4518281⟩,
  ⟨4279555,4518150⟩,
  ⟨4279417,4518018⟩,
  ⟨4279278,4517886⟩,
  ⟨4279140,4517754⟩,
  ⟨4279002,4517623⟩,
  ⟨4278863,4517491⟩,
  ⟨4278725,4517360⟩,
  ⟨4278587,4517228⟩,
  ⟨4278449,4517096⟩,
  ⟨4278311,4516965⟩,
  ⟨4278173,4516834⟩,
  ⟨4278034,4516702⟩,
  ⟨4277896,4516571⟩,
  ⟨4277758,4516439⟩,
  ⟨4277621,4516308⟩,
  ⟨4277483,4516177⟩,
  ⟨4277345,4516046⟩,
  ⟨4277207,4515915⟩
]

theorem screenB546400Block03200_03232 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03200 screenB546400Boundary03232 screenB546400Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3200 screenB546400Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03232_03264 : List CellEndpoint := [
  ⟨4277069,4515783⟩,
  ⟨4276931,4515652⟩,
  ⟨4276794,4515521⟩,
  ⟨4276656,4515390⟩,
  ⟨4276518,4515259⟩,
  ⟨4276381,4515128⟩,
  ⟨4276243,4514997⟩,
  ⟨4276106,4514866⟩,
  ⟨4275968,4514736⟩,
  ⟨4275831,4514605⟩,
  ⟨4275693,4514474⟩,
  ⟨4275556,4514343⟩,
  ⟨4275419,4514213⟩,
  ⟨4275281,4514082⟩,
  ⟨4275144,4513951⟩,
  ⟨4275007,4513821⟩,
  ⟨4274870,4513690⟩,
  ⟨4274733,4513560⟩,
  ⟨4274596,4513429⟩,
  ⟨4274459,4513299⟩,
  ⟨4274322,4513168⟩,
  ⟨4274185,4513038⟩,
  ⟨4274048,4512908⟩,
  ⟨4273911,4512777⟩,
  ⟨4273774,4512647⟩,
  ⟨4273637,4512517⟩,
  ⟨4273500,4512387⟩,
  ⟨4273364,4512257⟩,
  ⟨4273227,4512127⟩,
  ⟨4273090,4511996⟩,
  ⟨4272953,4511866⟩,
  ⟨4272817,4511736⟩
]

theorem screenB546400Block03232_03264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03232 screenB546400Boundary03264 screenB546400Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3232 screenB546400Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03264_03296 : List CellEndpoint := [
  ⟨4272680,4511606⟩,
  ⟨4272544,4511477⟩,
  ⟨4272407,4511347⟩,
  ⟨4272271,4511217⟩,
  ⟨4272134,4511087⟩,
  ⟨4271998,4510957⟩,
  ⟨4271862,4510827⟩,
  ⟨4271725,4510698⟩,
  ⟨4271589,4510568⟩,
  ⟨4271453,4510438⟩,
  ⟨4271317,4510309⟩,
  ⟨4271181,4510179⟩,
  ⟨4271045,4510050⟩,
  ⟨4270908,4509920⟩,
  ⟨4270772,4509791⟩,
  ⟨4270636,4509661⟩,
  ⟨4270500,4509532⟩,
  ⟨4270365,4509403⟩,
  ⟨4270229,4509273⟩,
  ⟨4270093,4509144⟩,
  ⟨4269957,4509015⟩,
  ⟨4269821,4508886⟩,
  ⟨4269685,4508756⟩,
  ⟨4269550,4508627⟩,
  ⟨4269414,4508498⟩,
  ⟨4269279,4508369⟩,
  ⟨4269143,4508240⟩,
  ⟨4269007,4508111⟩,
  ⟨4268872,4507982⟩,
  ⟨4268736,4507853⟩,
  ⟨4268601,4507724⟩,
  ⟨4268466,4507596⟩
]

theorem screenB546400Block03264_03296 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03264 screenB546400Boundary03296 screenB546400Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3264 screenB546400Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03296_03328 : List CellEndpoint := [
  ⟨4268330,4507467⟩,
  ⟨4268195,4507338⟩,
  ⟨4268060,4507209⟩,
  ⟨4267924,4507081⟩,
  ⟨4267789,4506952⟩,
  ⟨4267654,4506823⟩,
  ⟨4267519,4506695⟩,
  ⟨4267384,4506566⟩,
  ⟨4267249,4506438⟩,
  ⟨4267114,4506309⟩,
  ⟨4266979,4506181⟩,
  ⟨4266844,4506052⟩,
  ⟨4266709,4505924⟩,
  ⟨4266574,4505796⟩,
  ⟨4266439,4505667⟩,
  ⟨4266304,4505539⟩,
  ⟨4266169,4505411⟩,
  ⟨4266035,4505282⟩,
  ⟨4265900,4505154⟩,
  ⟨4265765,4505026⟩,
  ⟨4265631,4504898⟩,
  ⟨4265496,4504770⟩,
  ⟨4265362,4504642⟩,
  ⟨4265227,4504514⟩,
  ⟨4265093,4504386⟩,
  ⟨4264958,4504258⟩,
  ⟨4264824,4504130⟩,
  ⟨4264689,4504002⟩,
  ⟨4264555,4503875⟩,
  ⟨4264421,4503747⟩,
  ⟨4264287,4503619⟩,
  ⟨4264152,4503491⟩
]

theorem screenB546400Block03296_03328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03296 screenB546400Boundary03328 screenB546400Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3296 screenB546400Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03328_03360 : List CellEndpoint := [
  ⟨4264018,4503364⟩,
  ⟨4263884,4503236⟩,
  ⟨4263750,4503108⟩,
  ⟨4263616,4502981⟩,
  ⟨4263482,4502853⟩,
  ⟨4263348,4502726⟩,
  ⟨4263214,4502598⟩,
  ⟨4263080,4502471⟩,
  ⟨4262946,4502344⟩,
  ⟨4262812,4502216⟩,
  ⟨4262678,4502089⟩,
  ⟨4262544,4501962⟩,
  ⟨4262411,4501834⟩,
  ⟨4262277,4501707⟩,
  ⟨4262143,4501580⟩,
  ⟨4262010,4501453⟩,
  ⟨4261876,4501326⟩,
  ⟨4261743,4501198⟩,
  ⟨4261609,4501071⟩,
  ⟨4261476,4500944⟩,
  ⟨4261342,4500817⟩,
  ⟨4261209,4500691⟩,
  ⟨4261075,4500564⟩,
  ⟨4260942,4500437⟩,
  ⟨4260809,4500310⟩,
  ⟨4260675,4500183⟩,
  ⟨4260542,4500056⟩,
  ⟨4260409,4499930⟩,
  ⟨4260276,4499803⟩,
  ⟨4260143,4499676⟩,
  ⟨4260009,4499550⟩,
  ⟨4259876,4499423⟩
]

theorem screenB546400Block03328_03360 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03328 screenB546400Boundary03360 screenB546400Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3328 screenB546400Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03360_03392 : List CellEndpoint := [
  ⟨4259743,4499296⟩,
  ⟨4259610,4499170⟩,
  ⟨4259477,4499043⟩,
  ⟨4259344,4498917⟩,
  ⟨4259212,4498790⟩,
  ⟨4259079,4498664⟩,
  ⟨4258946,4498538⟩,
  ⟨4258813,4498411⟩,
  ⟨4258680,4498285⟩,
  ⟨4258548,4498159⟩,
  ⟨4258415,4498033⟩,
  ⟨4258282,4497906⟩,
  ⟨4258150,4497780⟩,
  ⟨4258017,4497654⟩,
  ⟨4257885,4497528⟩,
  ⟨4257752,4497402⟩,
  ⟨4257620,4497276⟩,
  ⟨4257487,4497150⟩,
  ⟨4257355,4497024⟩,
  ⟨4257223,4496898⟩,
  ⟨4257090,4496772⟩,
  ⟨4256958,4496646⟩,
  ⟨4256826,4496521⟩,
  ⟨4256694,4496395⟩,
  ⟨4256561,4496269⟩,
  ⟨4256429,4496143⟩,
  ⟨4256297,4496018⟩,
  ⟨4256165,4495892⟩,
  ⟨4256033,4495766⟩,
  ⟨4255901,4495641⟩,
  ⟨4255769,4495515⟩,
  ⟨4255637,4495390⟩
]

theorem screenB546400Block03360_03392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03360 screenB546400Boundary03392 screenB546400Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3360 screenB546400Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03392_03424 : List CellEndpoint := [
  ⟨4255505,4495264⟩,
  ⟨4255373,4495139⟩,
  ⟨4255242,4495013⟩,
  ⟨4255110,4494888⟩,
  ⟨4254978,4494763⟩,
  ⟨4254846,4494637⟩,
  ⟨4254715,4494512⟩,
  ⟨4254583,4494387⟩,
  ⟨4254451,4494262⟩,
  ⟨4254320,4494137⟩,
  ⟨4254188,4494011⟩,
  ⟨4254057,4493886⟩,
  ⟨4253925,4493761⟩,
  ⟨4253794,4493636⟩,
  ⟨4253662,4493511⟩,
  ⟨4253531,4493386⟩,
  ⟨4253400,4493261⟩,
  ⟨4253268,4493136⟩,
  ⟨4253137,4493012⟩,
  ⟨4253006,4492887⟩,
  ⟨4252875,4492762⟩,
  ⟨4252744,4492637⟩,
  ⟨4252612,4492512⟩,
  ⟨4252481,4492388⟩,
  ⟨4252350,4492263⟩,
  ⟨4252219,4492138⟩,
  ⟨4252088,4492014⟩,
  ⟨4251957,4491889⟩,
  ⟨4251826,4491765⟩,
  ⟨4251696,4491640⟩,
  ⟨4251565,4491516⟩,
  ⟨4251434,4491391⟩
]

theorem screenB546400Block03392_03424 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03392 screenB546400Boundary03424 screenB546400Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3392 screenB546400Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03424_03456 : List CellEndpoint := [
  ⟨4251303,4491267⟩,
  ⟨4251172,4491143⟩,
  ⟨4251042,4491018⟩,
  ⟨4250911,4490894⟩,
  ⟨4250780,4490770⟩,
  ⟨4250650,4490645⟩,
  ⟨4250519,4490521⟩,
  ⟨4250389,4490397⟩,
  ⟨4250258,4490273⟩,
  ⟨4250128,4490149⟩,
  ⟨4249997,4490025⟩,
  ⟨4249867,4489901⟩,
  ⟨4249736,4489777⟩,
  ⟨4249606,4489653⟩,
  ⟨4249476,4489529⟩,
  ⟨4249346,4489405⟩,
  ⟨4249215,4489281⟩,
  ⟨4249085,4489157⟩,
  ⟨4248955,4489033⟩,
  ⟨4248825,4488909⟩,
  ⟨4248695,4488786⟩,
  ⟨4248565,4488662⟩,
  ⟨4248435,4488538⟩,
  ⟨4248305,4488415⟩,
  ⟨4248175,4488291⟩,
  ⟨4248045,4488168⟩,
  ⟨4247915,4488044⟩,
  ⟨4247785,4487920⟩,
  ⟨4247655,4487797⟩,
  ⟨4247525,4487674⟩,
  ⟨4247396,4487550⟩,
  ⟨4247266,4487427⟩
]

theorem screenB546400Block03424_03456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03424 screenB546400Boundary03456 screenB546400Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3424 screenB546400Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03456_03488 : List CellEndpoint := [
  ⟨4247136,4487303⟩,
  ⟨4247007,4487180⟩,
  ⟨4246877,4487057⟩,
  ⟨4246747,4486934⟩,
  ⟨4246618,4486810⟩,
  ⟨4246488,4486687⟩,
  ⟨4246359,4486564⟩,
  ⟨4246229,4486441⟩,
  ⟨4246100,4486318⟩,
  ⟨4245971,4486195⟩,
  ⟨4245841,4486072⟩,
  ⟨4245712,4485949⟩,
  ⟨4245583,4485826⟩,
  ⟨4245454,4485703⟩,
  ⟨4245324,4485580⟩,
  ⟨4245195,4485457⟩,
  ⟨4245066,4485334⟩,
  ⟨4244937,4485211⟩,
  ⟨4244808,4485089⟩,
  ⟨4244679,4484966⟩,
  ⟨4244550,4484843⟩,
  ⟨4244421,4484720⟩,
  ⟨4244292,4484598⟩,
  ⟨4244163,4484475⟩,
  ⟨4244034,4484353⟩,
  ⟨4243905,4484230⟩,
  ⟨4243776,4484108⟩,
  ⟨4243648,4483985⟩,
  ⟨4243519,4483863⟩,
  ⟨4243390,4483740⟩,
  ⟨4243261,4483618⟩,
  ⟨4243133,4483496⟩
]

theorem screenB546400Block03456_03488 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03456 screenB546400Boundary03488 screenB546400Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3456 screenB546400Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03488_03520 : List CellEndpoint := [
  ⟨4243004,4483373⟩,
  ⟨4242876,4483251⟩,
  ⟨4242747,4483129⟩,
  ⟨4242619,4483006⟩,
  ⟨4242490,4482884⟩,
  ⟨4242362,4482762⟩,
  ⟨4242233,4482640⟩,
  ⟨4242105,4482518⟩,
  ⟨4241977,4482396⟩,
  ⟨4241848,4482274⟩,
  ⟨4241720,4482152⟩,
  ⟨4241592,4482030⟩,
  ⟨4241464,4481908⟩,
  ⟨4241335,4481786⟩,
  ⟨4241207,4481664⟩,
  ⟨4241079,4481542⟩,
  ⟨4240951,4481420⟩,
  ⟨4240823,4481299⟩,
  ⟨4240695,4481177⟩,
  ⟨4240567,4481055⟩,
  ⟨4240439,4480934⟩,
  ⟨4240311,4480812⟩,
  ⟨4240183,4480690⟩,
  ⟨4240055,4480569⟩,
  ⟨4239928,4480447⟩,
  ⟨4239800,4480326⟩,
  ⟨4239672,4480204⟩,
  ⟨4239544,4480083⟩,
  ⟨4239417,4479961⟩,
  ⟨4239289,4479840⟩,
  ⟨4239161,4479718⟩,
  ⟨4239034,4479597⟩
]

theorem screenB546400Block03488_03520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03488 screenB546400Boundary03520 screenB546400Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3488 screenB546400Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03520_03552 : List CellEndpoint := [
  ⟨4238906,4479476⟩,
  ⟨4238779,4479355⟩,
  ⟨4238651,4479233⟩,
  ⟨4238524,4479112⟩,
  ⟨4238396,4478991⟩,
  ⟨4238269,4478870⟩,
  ⟨4238142,4478749⟩,
  ⟨4238014,4478628⟩,
  ⟨4237887,4478507⟩,
  ⟨4237760,4478386⟩,
  ⟨4237633,4478265⟩,
  ⟨4237505,4478144⟩,
  ⟨4237378,4478023⟩,
  ⟨4237251,4477902⟩,
  ⟨4237124,4477781⟩,
  ⟨4236997,4477660⟩,
  ⟨4236870,4477539⟩,
  ⟨4236743,4477418⟩,
  ⟨4236616,4477298⟩,
  ⟨4236489,4477177⟩,
  ⟨4236362,4477056⟩,
  ⟨4236235,4476936⟩,
  ⟨4236108,4476815⟩,
  ⟨4235982,4476695⟩,
  ⟨4235855,4476574⟩,
  ⟨4235728,4476453⟩,
  ⟨4235601,4476333⟩,
  ⟨4235475,4476212⟩,
  ⟨4235348,4476092⟩,
  ⟨4235221,4475972⟩,
  ⟨4235095,4475851⟩,
  ⟨4234968,4475731⟩
]

theorem screenB546400Block03520_03552 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03520 screenB546400Boundary03552 screenB546400Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3520 screenB546400Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03552_03584 : List CellEndpoint := [
  ⟨4234842,4475611⟩,
  ⟨4234715,4475490⟩,
  ⟨4234589,4475370⟩,
  ⟨4234462,4475250⟩,
  ⟨4234336,4475130⟩,
  ⟨4234210,4475010⟩,
  ⟨4234083,4474889⟩,
  ⟨4233957,4474769⟩,
  ⟨4233831,4474649⟩,
  ⟨4233705,4474529⟩,
  ⟨4233578,4474409⟩,
  ⟨4233452,4474289⟩,
  ⟨4233326,4474169⟩,
  ⟨4233200,4474049⟩,
  ⟨4233074,4473930⟩,
  ⟨4232948,4473810⟩,
  ⟨4232822,4473690⟩,
  ⟨4232696,4473570⟩,
  ⟨4232570,4473450⟩,
  ⟨4232444,4473331⟩,
  ⟨4232318,4473211⟩,
  ⟨4232192,4473091⟩,
  ⟨4232067,4472972⟩,
  ⟨4231941,4472852⟩,
  ⟨4231815,4472733⟩,
  ⟨4231689,4472613⟩,
  ⟨4231564,4472493⟩,
  ⟨4231438,4472374⟩,
  ⟨4231312,4472255⟩,
  ⟨4231187,4472135⟩,
  ⟨4231061,4472016⟩,
  ⟨4230936,4471896⟩
]

theorem screenB546400Block03552_03584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03552 screenB546400Boundary03584 screenB546400Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3552 screenB546400Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03584_03616 : List CellEndpoint := [
  ⟨4230810,4471777⟩,
  ⟨4230685,4471658⟩,
  ⟨4230559,4471539⟩,
  ⟨4230434,4471419⟩,
  ⟨4230309,4471300⟩,
  ⟨4230183,4471181⟩,
  ⟨4230058,4471062⟩,
  ⟨4229933,4470943⟩,
  ⟨4229807,4470824⟩,
  ⟨4229682,4470705⟩,
  ⟨4229557,4470586⟩,
  ⟨4229432,4470467⟩,
  ⟨4229307,4470348⟩,
  ⟨4229182,4470229⟩,
  ⟨4229057,4470110⟩,
  ⟨4228932,4469991⟩,
  ⟨4228807,4469872⟩,
  ⟨4228682,4469753⟩,
  ⟨4228557,4469634⟩,
  ⟨4228432,4469516⟩,
  ⟨4228307,4469397⟩,
  ⟨4228182,4469278⟩,
  ⟨4228057,4469160⟩,
  ⟨4227933,4469041⟩,
  ⟨4227808,4468922⟩,
  ⟨4227683,4468804⟩,
  ⟨4227559,4468685⟩,
  ⟨4227434,4468567⟩,
  ⟨4227309,4468448⟩,
  ⟨4227185,4468330⟩,
  ⟨4227060,4468211⟩,
  ⟨4226936,4468093⟩
]

theorem screenB546400Block03584_03616 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03584 screenB546400Boundary03616 screenB546400Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3584 screenB546400Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03616_03648 : List CellEndpoint := [
  ⟨4226811,4467975⟩,
  ⟨4226687,4467856⟩,
  ⟨4226562,4467738⟩,
  ⟨4226438,4467620⟩,
  ⟨4226313,4467501⟩,
  ⟨4226189,4467383⟩,
  ⟨4226065,4467265⟩,
  ⟨4225941,4467147⟩,
  ⟨4225816,4467029⟩,
  ⟨4225692,4466911⟩,
  ⟨4225568,4466793⟩,
  ⟨4225444,4466675⟩,
  ⟨4225320,4466557⟩,
  ⟨4225196,4466439⟩,
  ⟨4225072,4466321⟩,
  ⟨4224948,4466203⟩,
  ⟨4224824,4466085⟩,
  ⟨4224700,4465967⟩,
  ⟨4224576,4465849⟩,
  ⟨4224452,4465731⟩,
  ⟨4224328,4465614⟩,
  ⟨4224204,4465496⟩,
  ⟨4224080,4465378⟩,
  ⟨4223956,4465261⟩,
  ⟨4223833,4465143⟩,
  ⟨4223709,4465025⟩,
  ⟨4223585,4464908⟩,
  ⟨4223462,4464790⟩,
  ⟨4223338,4464673⟩,
  ⟨4223214,4464555⟩,
  ⟨4223091,4464438⟩,
  ⟨4222967,4464320⟩
]

theorem screenB546400Block03616_03648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03616 screenB546400Boundary03648 screenB546400Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3616 screenB546400Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03648_03680 : List CellEndpoint := [
  ⟨4222844,4464203⟩,
  ⟨4222720,4464085⟩,
  ⟨4222597,4463968⟩,
  ⟨4222473,4463851⟩,
  ⟨4222350,4463733⟩,
  ⟨4222227,4463616⟩,
  ⟨4222103,4463499⟩,
  ⟨4221980,4463382⟩,
  ⟨4221857,4463264⟩,
  ⟨4221734,4463147⟩,
  ⟨4221610,4463030⟩,
  ⟨4221487,4462913⟩,
  ⟨4221364,4462796⟩,
  ⟨4221241,4462679⟩,
  ⟨4221118,4462562⟩,
  ⟨4220995,4462445⟩,
  ⟨4220872,4462328⟩,
  ⟨4220749,4462211⟩,
  ⟨4220626,4462094⟩,
  ⟨4220503,4461977⟩,
  ⟨4220380,4461861⟩,
  ⟨4220257,4461744⟩,
  ⟨4220134,4461627⟩,
  ⟨4220012,4461510⟩,
  ⟨4219889,4461394⟩,
  ⟨4219766,4461277⟩,
  ⟨4219643,4461160⟩,
  ⟨4219521,4461044⟩,
  ⟨4219398,4460927⟩,
  ⟨4219275,4460810⟩,
  ⟨4219153,4460694⟩,
  ⟨4219030,4460577⟩
]

theorem screenB546400Block03648_03680 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03648 screenB546400Boundary03680 screenB546400Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3648 screenB546400Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03680_03712 : List CellEndpoint := [
  ⟨4218908,4460461⟩,
  ⟨4218785,4460344⟩,
  ⟨4218663,4460228⟩,
  ⟨4218540,4460112⟩,
  ⟨4218418,4459995⟩,
  ⟨4218296,4459879⟩,
  ⟨4218173,4459763⟩,
  ⟨4218051,4459646⟩,
  ⟨4217929,4459530⟩,
  ⟨4217806,4459414⟩,
  ⟨4217684,4459298⟩,
  ⟨4217562,4459181⟩,
  ⟨4217440,4459065⟩,
  ⟨4217318,4458949⟩,
  ⟨4217195,4458833⟩,
  ⟨4217073,4458717⟩,
  ⟨4216951,4458601⟩,
  ⟨4216829,4458485⟩,
  ⟨4216707,4458369⟩,
  ⟨4216585,4458253⟩,
  ⟨4216463,4458137⟩,
  ⟨4216341,4458021⟩,
  ⟨4216220,4457906⟩,
  ⟨4216098,4457790⟩,
  ⟨4215976,4457674⟩,
  ⟨4215854,4457558⟩,
  ⟨4215732,4457442⟩,
  ⟨4215611,4457327⟩,
  ⟨4215489,4457211⟩,
  ⟨4215367,4457095⟩,
  ⟨4215246,4456980⟩,
  ⟨4215124,4456864⟩
]

theorem screenB546400Block03680_03712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03680 screenB546400Boundary03712 screenB546400Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3680 screenB546400Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03712_03744 : List CellEndpoint := [
  ⟨4215002,4456749⟩,
  ⟨4214881,4456633⟩,
  ⟨4214759,4456518⟩,
  ⟨4214638,4456402⟩,
  ⟨4214516,4456287⟩,
  ⟨4214395,4456171⟩,
  ⟨4214274,4456056⟩,
  ⟨4214152,4455940⟩,
  ⟨4214031,4455825⟩,
  ⟨4213910,4455710⟩,
  ⟨4213788,4455595⟩,
  ⟨4213667,4455479⟩,
  ⟨4213546,4455364⟩,
  ⟨4213425,4455249⟩,
  ⟨4213303,4455134⟩,
  ⟨4213182,4455019⟩,
  ⟨4213061,4454903⟩,
  ⟨4212940,4454788⟩,
  ⟨4212819,4454673⟩,
  ⟨4212698,4454558⟩,
  ⟨4212577,4454443⟩,
  ⟨4212456,4454328⟩,
  ⟨4212335,4454213⟩,
  ⟨4212214,4454098⟩,
  ⟨4212093,4453983⟩,
  ⟨4211973,4453869⟩,
  ⟨4211852,4453754⟩,
  ⟨4211731,4453639⟩,
  ⟨4211610,4453524⟩,
  ⟨4211489,4453409⟩,
  ⟨4211369,4453295⟩,
  ⟨4211248,4453180⟩
]

theorem screenB546400Block03712_03744 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03712 screenB546400Boundary03744 screenB546400Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3712 screenB546400Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03744_03776 : List CellEndpoint := [
  ⟨4211127,4453065⟩,
  ⟨4211007,4452951⟩,
  ⟨4210886,4452836⟩,
  ⟨4210766,4452722⟩,
  ⟨4210645,4452607⟩,
  ⟨4210525,4452492⟩,
  ⟨4210404,4452378⟩,
  ⟨4210284,4452264⟩,
  ⟨4210163,4452149⟩,
  ⟨4210043,4452035⟩,
  ⟨4209923,4451920⟩,
  ⟨4209802,4451806⟩,
  ⟨4209682,4451692⟩,
  ⟨4209562,4451577⟩,
  ⟨4209441,4451463⟩,
  ⟨4209321,4451349⟩,
  ⟨4209201,4451235⟩,
  ⟨4209081,4451120⟩,
  ⟨4208961,4451006⟩,
  ⟨4208841,4450892⟩,
  ⟨4208721,4450778⟩,
  ⟨4208601,4450664⟩,
  ⟨4208481,4450550⟩,
  ⟨4208361,4450436⟩,
  ⟨4208241,4450322⟩,
  ⟨4208121,4450208⟩,
  ⟨4208001,4450094⟩,
  ⟨4207881,4449980⟩,
  ⟨4207761,4449866⟩,
  ⟨4207641,4449752⟩,
  ⟨4207522,4449638⟩,
  ⟨4207402,4449525⟩
]

theorem screenB546400Block03744_03776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03744 screenB546400Boundary03776 screenB546400Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3744 screenB546400Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03776_03808 : List CellEndpoint := [
  ⟨4207282,4449411⟩,
  ⟨4207162,4449297⟩,
  ⟨4207043,4449183⟩,
  ⟨4206923,4449070⟩,
  ⟨4206804,4448956⟩,
  ⟨4206684,4448842⟩,
  ⟨4206564,4448729⟩,
  ⟨4206445,4448615⟩,
  ⟨4206325,4448501⟩,
  ⟨4206206,4448388⟩,
  ⟨4206087,4448274⟩,
  ⟨4205967,4448161⟩,
  ⟨4205848,4448048⟩,
  ⟨4205728,4447934⟩,
  ⟨4205609,4447821⟩,
  ⟨4205490,4447707⟩,
  ⟨4205371,4447594⟩,
  ⟨4205251,4447481⟩,
  ⟨4205132,4447367⟩,
  ⟨4205013,4447254⟩,
  ⟨4204894,4447141⟩,
  ⟨4204775,4447028⟩,
  ⟨4204656,4446915⟩,
  ⟨4204536,4446801⟩,
  ⟨4204417,4446688⟩,
  ⟨4204298,4446575⟩,
  ⟨4204179,4446462⟩,
  ⟨4204061,4446349⟩,
  ⟨4203942,4446236⟩,
  ⟨4203823,4446123⟩,
  ⟨4203704,4446010⟩,
  ⟨4203585,4445897⟩
]

theorem screenB546400Block03776_03808 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03776 screenB546400Boundary03808 screenB546400Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3776 screenB546400Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03808_03840 : List CellEndpoint := [
  ⟨4203466,4445784⟩,
  ⟨4203347,4445671⟩,
  ⟨4203229,4445558⟩,
  ⟨4203110,4445446⟩,
  ⟨4202991,4445333⟩,
  ⟨4202873,4445220⟩,
  ⟨4202754,4445107⟩,
  ⟨4202635,4444995⟩,
  ⟨4202517,4444882⟩,
  ⟨4202398,4444769⟩,
  ⟨4202280,4444657⟩,
  ⟨4202161,4444544⟩,
  ⟨4202043,4444431⟩,
  ⟨4201924,4444319⟩,
  ⟨4201806,4444206⟩,
  ⟨4201687,4444094⟩,
  ⟨4201569,4443981⟩,
  ⟨4201451,4443869⟩,
  ⟨4201332,4443756⟩,
  ⟨4201214,4443644⟩,
  ⟨4201096,4443532⟩,
  ⟨4200978,4443419⟩,
  ⟨4200859,4443307⟩,
  ⟨4200741,4443195⟩,
  ⟨4200623,4443083⟩,
  ⟨4200505,4442970⟩,
  ⟨4200387,4442858⟩,
  ⟨4200269,4442746⟩,
  ⟨4200151,4442634⟩,
  ⟨4200033,4442522⟩,
  ⟨4199915,4442409⟩,
  ⟨4199797,4442297⟩
]

theorem screenB546400Block03808_03840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03808 screenB546400Boundary03840 screenB546400Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3808 screenB546400Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03840_03872 : List CellEndpoint := [
  ⟨4199679,4442185⟩,
  ⟨4199561,4442073⟩,
  ⟨4199443,4441961⟩,
  ⟨4199325,4441849⟩,
  ⟨4199208,4441737⟩,
  ⟨4199090,4441626⟩,
  ⟨4198972,4441514⟩,
  ⟨4198854,4441402⟩,
  ⟨4198737,4441290⟩,
  ⟨4198619,4441178⟩,
  ⟨4198501,4441066⟩,
  ⟨4198384,4440955⟩,
  ⟨4198266,4440843⟩,
  ⟨4198149,4440731⟩,
  ⟨4198031,4440619⟩,
  ⟨4197914,4440508⟩,
  ⟨4197796,4440396⟩,
  ⟨4197679,4440285⟩,
  ⟨4197561,4440173⟩,
  ⟨4197444,4440061⟩,
  ⟨4197326,4439950⟩,
  ⟨4197209,4439838⟩,
  ⟨4197092,4439727⟩,
  ⟨4196974,4439616⟩,
  ⟨4196857,4439504⟩,
  ⟨4196740,4439393⟩,
  ⟨4196623,4439281⟩,
  ⟨4196506,4439170⟩,
  ⟨4196388,4439059⟩,
  ⟨4196271,4438947⟩,
  ⟨4196154,4438836⟩,
  ⟨4196037,4438725⟩
]

theorem screenB546400Block03840_03872 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03840 screenB546400Boundary03872 screenB546400Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3840 screenB546400Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03872_03904 : List CellEndpoint := [
  ⟨4195920,4438614⟩,
  ⟨4195803,4438503⟩,
  ⟨4195686,4438391⟩,
  ⟨4195569,4438280⟩,
  ⟨4195452,4438169⟩,
  ⟨4195335,4438058⟩,
  ⟨4195218,4437947⟩,
  ⟨4195102,4437836⟩,
  ⟨4194985,4437725⟩,
  ⟨4194868,4437614⟩,
  ⟨4194751,4437503⟩,
  ⟨4194635,4437392⟩,
  ⟨4194518,4437281⟩,
  ⟨4194401,4437170⟩,
  ⟨4194284,4437060⟩,
  ⟨4194168,4436949⟩,
  ⟨4194051,4436838⟩,
  ⟨4193935,4436727⟩,
  ⟨4193818,4436616⟩,
  ⟨4193702,4436506⟩,
  ⟨4193585,4436395⟩,
  ⟨4193469,4436284⟩,
  ⟨4193352,4436174⟩,
  ⟨4193236,4436063⟩,
  ⟨4193119,4435953⟩,
  ⟨4193003,4435842⟩,
  ⟨4192887,4435732⟩,
  ⟨4192770,4435621⟩,
  ⟨4192654,4435511⟩,
  ⟨4192538,4435400⟩,
  ⟨4192422,4435290⟩,
  ⟨4192305,4435179⟩
]

theorem screenB546400Block03872_03904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03872 screenB546400Boundary03904 screenB546400Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3872 screenB546400Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03904_03936 : List CellEndpoint := [
  ⟨4192189,4435069⟩,
  ⟨4192073,4434959⟩,
  ⟨4191957,4434848⟩,
  ⟨4191841,4434738⟩,
  ⟨4191725,4434628⟩,
  ⟨4191609,4434517⟩,
  ⟨4191493,4434407⟩,
  ⟨4191377,4434297⟩,
  ⟨4191261,4434187⟩,
  ⟨4191145,4434077⟩,
  ⟨4191029,4433967⟩,
  ⟨4190913,4433856⟩,
  ⟨4190797,4433746⟩,
  ⟨4190681,4433636⟩,
  ⟨4190566,4433526⟩,
  ⟨4190450,4433416⟩,
  ⟨4190334,4433306⟩,
  ⟨4190218,4433196⟩,
  ⟨4190103,4433087⟩,
  ⟨4189987,4432977⟩,
  ⟨4189871,4432867⟩,
  ⟨4189756,4432757⟩,
  ⟨4189640,4432647⟩,
  ⟨4189525,4432537⟩,
  ⟨4189409,4432428⟩,
  ⟨4189294,4432318⟩,
  ⟨4189178,4432208⟩,
  ⟨4189063,4432098⟩,
  ⟨4188947,4431989⟩,
  ⟨4188832,4431879⟩,
  ⟨4188716,4431770⟩,
  ⟨4188601,4431660⟩
]

theorem screenB546400Block03904_03936 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03904 screenB546400Boundary03936 screenB546400Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3904 screenB546400Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03936_03968 : List CellEndpoint := [
  ⟨4188486,4431550⟩,
  ⟨4188370,4431441⟩,
  ⟨4188255,4431331⟩,
  ⟨4188140,4431222⟩,
  ⟨4188025,4431112⟩,
  ⟨4187910,4431003⟩,
  ⟨4187794,4430894⟩,
  ⟨4187679,4430784⟩,
  ⟨4187564,4430675⟩,
  ⟨4187449,4430566⟩,
  ⟨4187334,4430456⟩,
  ⟨4187219,4430347⟩,
  ⟨4187104,4430238⟩,
  ⟨4186989,4430128⟩,
  ⟨4186874,4430019⟩,
  ⟨4186759,4429910⟩,
  ⟨4186644,4429801⟩,
  ⟨4186529,4429692⟩,
  ⟨4186414,4429583⟩,
  ⟨4186300,4429474⟩,
  ⟨4186185,4429365⟩,
  ⟨4186070,4429256⟩,
  ⟨4185955,4429147⟩,
  ⟨4185841,4429038⟩,
  ⟨4185726,4428929⟩,
  ⟨4185611,4428820⟩,
  ⟨4185497,4428711⟩,
  ⟨4185382,4428602⟩,
  ⟨4185267,4428493⟩,
  ⟨4185153,4428384⟩,
  ⟨4185038,4428275⟩,
  ⟨4184924,4428167⟩
]

theorem screenB546400Block03936_03968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03936 screenB546400Boundary03968 screenB546400Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3936 screenB546400Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03968_04000 : List CellEndpoint := [
  ⟨4184809,4428058⟩,
  ⟨4184695,4427949⟩,
  ⟨4184580,4427840⟩,
  ⟨4184466,4427732⟩,
  ⟨4184352,4427623⟩,
  ⟨4184237,4427514⟩,
  ⟨4184123,4427406⟩,
  ⟨4184009,4427297⟩,
  ⟨4183894,4427189⟩,
  ⟨4183780,4427080⟩,
  ⟨4183666,4426972⟩,
  ⟨4183552,4426863⟩,
  ⟨4183438,4426755⟩,
  ⟨4183323,4426646⟩,
  ⟨4183209,4426538⟩,
  ⟨4183095,4426430⟩,
  ⟨4182981,4426321⟩,
  ⟨4182867,4426213⟩,
  ⟨4182753,4426105⟩,
  ⟨4182639,4425996⟩,
  ⟨4182525,4425888⟩,
  ⟨4182411,4425780⟩,
  ⟨4182297,4425672⟩,
  ⟨4182183,4425563⟩,
  ⟨4182069,4425455⟩,
  ⟨4181956,4425347⟩,
  ⟨4181842,4425239⟩,
  ⟨4181728,4425131⟩,
  ⟨4181614,4425023⟩,
  ⟨4181501,4424915⟩,
  ⟨4181387,4424807⟩,
  ⟨4181273,4424699⟩
]

theorem screenB546400Block03968_04000 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03968 screenB546400Boundary04000 screenB546400Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 3968 screenB546400Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04000_04032 : List CellEndpoint := [
  ⟨4181159,4424591⟩,
  ⟨4181046,4424483⟩,
  ⟨4180932,4424375⟩,
  ⟨4180819,4424267⟩,
  ⟨4180705,4424159⟩,
  ⟨4180592,4424051⟩,
  ⟨4180478,4423944⟩,
  ⟨4180365,4423836⟩,
  ⟨4180251,4423728⟩,
  ⟨4180138,4423620⟩,
  ⟨4180024,4423513⟩,
  ⟨4179911,4423405⟩,
  ⟨4179798,4423297⟩,
  ⟨4179684,4423190⟩,
  ⟨4179571,4423082⟩,
  ⟨4179458,4422974⟩,
  ⟨4179344,4422867⟩,
  ⟨4179231,4422759⟩,
  ⟨4179118,4422652⟩,
  ⟨4179005,4422544⟩,
  ⟨4178892,4422437⟩,
  ⟨4178779,4422329⟩,
  ⟨4178665,4422222⟩,
  ⟨4178552,4422115⟩,
  ⟨4178439,4422007⟩,
  ⟨4178326,4421900⟩,
  ⟨4178213,4421793⟩,
  ⟨4178100,4421685⟩,
  ⟨4177987,4421578⟩,
  ⟨4177874,4421471⟩,
  ⟨4177762,4421363⟩,
  ⟨4177649,4421256⟩
]

theorem screenB546400Block04000_04032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04000 screenB546400Boundary04032 screenB546400Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4000 screenB546400Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04032_04064 : List CellEndpoint := [
  ⟨4177536,4421149⟩,
  ⟨4177423,4421042⟩,
  ⟨4177310,4420935⟩,
  ⟨4177197,4420828⟩,
  ⟨4177085,4420721⟩,
  ⟨4176972,4420614⟩,
  ⟨4176859,4420507⟩,
  ⟨4176747,4420400⟩,
  ⟨4176634,4420293⟩,
  ⟨4176521,4420186⟩,
  ⟨4176409,4420079⟩,
  ⟨4176296,4419972⟩,
  ⟨4176184,4419865⟩,
  ⟨4176071,4419758⟩,
  ⟨4175959,4419651⟩,
  ⟨4175846,4419544⟩,
  ⟨4175734,4419437⟩,
  ⟨4175621,4419331⟩,
  ⟨4175509,4419224⟩,
  ⟨4175397,4419117⟩,
  ⟨4175284,4419011⟩,
  ⟨4175172,4418904⟩,
  ⟨4175060,4418797⟩,
  ⟨4174947,4418691⟩,
  ⟨4174835,4418584⟩,
  ⟨4174723,4418477⟩,
  ⟨4174611,4418371⟩,
  ⟨4174499,4418264⟩,
  ⟨4174386,4418158⟩,
  ⟨4174274,4418051⟩,
  ⟨4174162,4417945⟩,
  ⟨4174050,4417838⟩
]

theorem screenB546400Block04032_04064 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04032 screenB546400Boundary04064 screenB546400Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4032 screenB546400Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows04064_04096 : List CellEndpoint := [
  ⟨4173938,4417732⟩,
  ⟨4173826,4417626⟩,
  ⟨4173714,4417519⟩,
  ⟨4173602,4417413⟩,
  ⟨4173490,4417307⟩,
  ⟨4173378,4417200⟩,
  ⟨4173266,4417094⟩,
  ⟨4173154,4416988⟩,
  ⟨4173043,4416882⟩,
  ⟨4172931,4416775⟩,
  ⟨4172819,4416669⟩,
  ⟨4172707,4416563⟩,
  ⟨4172595,4416457⟩,
  ⟨4172484,4416351⟩,
  ⟨4172372,4416245⟩,
  ⟨4172260,4416139⟩,
  ⟨4172149,4416033⟩,
  ⟨4172037,4415927⟩,
  ⟨4171925,4415821⟩,
  ⟨4171814,4415715⟩,
  ⟨4171702,4415609⟩,
  ⟨4171591,4415503⟩,
  ⟨4171479,4415397⟩,
  ⟨4171368,4415291⟩,
  ⟨4171256,4415185⟩,
  ⟨4171145,4415080⟩,
  ⟨4171034,4414974⟩,
  ⟨4170922,4414868⟩,
  ⟨4170811,4414762⟩,
  ⟨4170700,4414656⟩,
  ⟨4170588,4414551⟩,
  ⟨4170477,4414445⟩
]

theorem screenB546400Block04064_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04064 screenB546400Boundary04096 screenB546400Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 4064 screenB546400Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows03072_03136 : List CellEndpoint := screenB546400Rows03072_03104++screenB546400Rows03104_03136
theorem screenB546400Block03072_03136 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03072 screenB546400Boundary03136 screenB546400Rows03072_03136 :=
  screenB546400Block03072_03104.append screenB546400Block03104_03136

def screenB546400Rows03136_03200 : List CellEndpoint := screenB546400Rows03136_03168++screenB546400Rows03168_03200
theorem screenB546400Block03136_03200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03136 screenB546400Boundary03200 screenB546400Rows03136_03200 :=
  screenB546400Block03136_03168.append screenB546400Block03168_03200

def screenB546400Rows03072_03200 : List CellEndpoint := screenB546400Rows03072_03136++screenB546400Rows03136_03200
theorem screenB546400Block03072_03200 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03072 screenB546400Boundary03200 screenB546400Rows03072_03200 :=
  screenB546400Block03072_03136.append screenB546400Block03136_03200

def screenB546400Rows03200_03264 : List CellEndpoint := screenB546400Rows03200_03232++screenB546400Rows03232_03264
theorem screenB546400Block03200_03264 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03200 screenB546400Boundary03264 screenB546400Rows03200_03264 :=
  screenB546400Block03200_03232.append screenB546400Block03232_03264

def screenB546400Rows03264_03328 : List CellEndpoint := screenB546400Rows03264_03296++screenB546400Rows03296_03328
theorem screenB546400Block03264_03328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03264 screenB546400Boundary03328 screenB546400Rows03264_03328 :=
  screenB546400Block03264_03296.append screenB546400Block03296_03328

def screenB546400Rows03200_03328 : List CellEndpoint := screenB546400Rows03200_03264++screenB546400Rows03264_03328
theorem screenB546400Block03200_03328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03200 screenB546400Boundary03328 screenB546400Rows03200_03328 :=
  screenB546400Block03200_03264.append screenB546400Block03264_03328

def screenB546400Rows03072_03328 : List CellEndpoint := screenB546400Rows03072_03200++screenB546400Rows03200_03328
theorem screenB546400Block03072_03328 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03072 screenB546400Boundary03328 screenB546400Rows03072_03328 :=
  screenB546400Block03072_03200.append screenB546400Block03200_03328

def screenB546400Rows03328_03392 : List CellEndpoint := screenB546400Rows03328_03360++screenB546400Rows03360_03392
theorem screenB546400Block03328_03392 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03328 screenB546400Boundary03392 screenB546400Rows03328_03392 :=
  screenB546400Block03328_03360.append screenB546400Block03360_03392

def screenB546400Rows03392_03456 : List CellEndpoint := screenB546400Rows03392_03424++screenB546400Rows03424_03456
theorem screenB546400Block03392_03456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03392 screenB546400Boundary03456 screenB546400Rows03392_03456 :=
  screenB546400Block03392_03424.append screenB546400Block03424_03456

def screenB546400Rows03328_03456 : List CellEndpoint := screenB546400Rows03328_03392++screenB546400Rows03392_03456
theorem screenB546400Block03328_03456 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03328 screenB546400Boundary03456 screenB546400Rows03328_03456 :=
  screenB546400Block03328_03392.append screenB546400Block03392_03456

def screenB546400Rows03456_03520 : List CellEndpoint := screenB546400Rows03456_03488++screenB546400Rows03488_03520
theorem screenB546400Block03456_03520 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03456 screenB546400Boundary03520 screenB546400Rows03456_03520 :=
  screenB546400Block03456_03488.append screenB546400Block03488_03520

def screenB546400Rows03520_03584 : List CellEndpoint := screenB546400Rows03520_03552++screenB546400Rows03552_03584
theorem screenB546400Block03520_03584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03520 screenB546400Boundary03584 screenB546400Rows03520_03584 :=
  screenB546400Block03520_03552.append screenB546400Block03552_03584

def screenB546400Rows03456_03584 : List CellEndpoint := screenB546400Rows03456_03520++screenB546400Rows03520_03584
theorem screenB546400Block03456_03584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03456 screenB546400Boundary03584 screenB546400Rows03456_03584 :=
  screenB546400Block03456_03520.append screenB546400Block03520_03584

def screenB546400Rows03328_03584 : List CellEndpoint := screenB546400Rows03328_03456++screenB546400Rows03456_03584
theorem screenB546400Block03328_03584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03328 screenB546400Boundary03584 screenB546400Rows03328_03584 :=
  screenB546400Block03328_03456.append screenB546400Block03456_03584

def screenB546400Rows03072_03584 : List CellEndpoint := screenB546400Rows03072_03328++screenB546400Rows03328_03584
theorem screenB546400Block03072_03584 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03072 screenB546400Boundary03584 screenB546400Rows03072_03584 :=
  screenB546400Block03072_03328.append screenB546400Block03328_03584

def screenB546400Rows03584_03648 : List CellEndpoint := screenB546400Rows03584_03616++screenB546400Rows03616_03648
theorem screenB546400Block03584_03648 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03584 screenB546400Boundary03648 screenB546400Rows03584_03648 :=
  screenB546400Block03584_03616.append screenB546400Block03616_03648

def screenB546400Rows03648_03712 : List CellEndpoint := screenB546400Rows03648_03680++screenB546400Rows03680_03712
theorem screenB546400Block03648_03712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03648 screenB546400Boundary03712 screenB546400Rows03648_03712 :=
  screenB546400Block03648_03680.append screenB546400Block03680_03712

def screenB546400Rows03584_03712 : List CellEndpoint := screenB546400Rows03584_03648++screenB546400Rows03648_03712
theorem screenB546400Block03584_03712 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03584 screenB546400Boundary03712 screenB546400Rows03584_03712 :=
  screenB546400Block03584_03648.append screenB546400Block03648_03712

def screenB546400Rows03712_03776 : List CellEndpoint := screenB546400Rows03712_03744++screenB546400Rows03744_03776
theorem screenB546400Block03712_03776 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03712 screenB546400Boundary03776 screenB546400Rows03712_03776 :=
  screenB546400Block03712_03744.append screenB546400Block03744_03776

def screenB546400Rows03776_03840 : List CellEndpoint := screenB546400Rows03776_03808++screenB546400Rows03808_03840
theorem screenB546400Block03776_03840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03776 screenB546400Boundary03840 screenB546400Rows03776_03840 :=
  screenB546400Block03776_03808.append screenB546400Block03808_03840

def screenB546400Rows03712_03840 : List CellEndpoint := screenB546400Rows03712_03776++screenB546400Rows03776_03840
theorem screenB546400Block03712_03840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03712 screenB546400Boundary03840 screenB546400Rows03712_03840 :=
  screenB546400Block03712_03776.append screenB546400Block03776_03840

def screenB546400Rows03584_03840 : List CellEndpoint := screenB546400Rows03584_03712++screenB546400Rows03712_03840
theorem screenB546400Block03584_03840 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03584 screenB546400Boundary03840 screenB546400Rows03584_03840 :=
  screenB546400Block03584_03712.append screenB546400Block03712_03840

def screenB546400Rows03840_03904 : List CellEndpoint := screenB546400Rows03840_03872++screenB546400Rows03872_03904
theorem screenB546400Block03840_03904 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03840 screenB546400Boundary03904 screenB546400Rows03840_03904 :=
  screenB546400Block03840_03872.append screenB546400Block03872_03904

def screenB546400Rows03904_03968 : List CellEndpoint := screenB546400Rows03904_03936++screenB546400Rows03936_03968
theorem screenB546400Block03904_03968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03904 screenB546400Boundary03968 screenB546400Rows03904_03968 :=
  screenB546400Block03904_03936.append screenB546400Block03936_03968

def screenB546400Rows03840_03968 : List CellEndpoint := screenB546400Rows03840_03904++screenB546400Rows03904_03968
theorem screenB546400Block03840_03968 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03840 screenB546400Boundary03968 screenB546400Rows03840_03968 :=
  screenB546400Block03840_03904.append screenB546400Block03904_03968

def screenB546400Rows03968_04032 : List CellEndpoint := screenB546400Rows03968_04000++screenB546400Rows04000_04032
theorem screenB546400Block03968_04032 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03968 screenB546400Boundary04032 screenB546400Rows03968_04032 :=
  screenB546400Block03968_04000.append screenB546400Block04000_04032

def screenB546400Rows04032_04096 : List CellEndpoint := screenB546400Rows04032_04064++screenB546400Rows04064_04096
theorem screenB546400Block04032_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary04032 screenB546400Boundary04096 screenB546400Rows04032_04096 :=
  screenB546400Block04032_04064.append screenB546400Block04064_04096

def screenB546400Rows03968_04096 : List CellEndpoint := screenB546400Rows03968_04032++screenB546400Rows04032_04096
theorem screenB546400Block03968_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03968 screenB546400Boundary04096 screenB546400Rows03968_04096 :=
  screenB546400Block03968_04032.append screenB546400Block04032_04096

def screenB546400Rows03840_04096 : List CellEndpoint := screenB546400Rows03840_03968++screenB546400Rows03968_04096
theorem screenB546400Block03840_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03840 screenB546400Boundary04096 screenB546400Rows03840_04096 :=
  screenB546400Block03840_03968.append screenB546400Block03968_04096

def screenB546400Rows03584_04096 : List CellEndpoint := screenB546400Rows03584_03840++screenB546400Rows03840_04096
theorem screenB546400Block03584_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03584 screenB546400Boundary04096 screenB546400Rows03584_04096 :=
  screenB546400Block03584_03840.append screenB546400Block03840_04096

def screenB546400Rows03072_04096 : List CellEndpoint := screenB546400Rows03072_03584++screenB546400Rows03584_04096
theorem screenB546400Block03072_04096 : GridCertificateBlock screenB546400Parameters screenB546400Boundary03072 screenB546400Boundary04096 screenB546400Rows03072_04096 :=
  screenB546400Block03072_03584.append screenB546400Block03584_04096

end V8.RealModel.ScreenGrid
