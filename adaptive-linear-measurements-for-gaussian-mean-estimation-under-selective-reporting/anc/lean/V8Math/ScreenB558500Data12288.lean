import V8Math.ScreenB558500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB558500Rows12288_12320 : List CellEndpoint := [
  ⟨3640954,3918257⟩,
  ⟨3640911,3918217⟩,
  ⟨3640868,3918178⟩,
  ⟨3640825,3918139⟩,
  ⟨3640782,3918100⟩,
  ⟨3640738,3918060⟩,
  ⟨3640695,3918021⟩,
  ⟨3640652,3917982⟩,
  ⟨3640609,3917943⟩,
  ⟨3640566,3917904⟩,
  ⟨3640523,3917864⟩,
  ⟨3640480,3917825⟩,
  ⟨3640436,3917786⟩,
  ⟨3640393,3917747⟩,
  ⟨3640350,3917708⟩,
  ⟨3640307,3917668⟩,
  ⟨3640264,3917629⟩,
  ⟨3640221,3917590⟩,
  ⟨3640178,3917551⟩,
  ⟨3640135,3917512⟩,
  ⟨3640092,3917472⟩,
  ⟨3640048,3917433⟩,
  ⟨3640005,3917394⟩,
  ⟨3639962,3917355⟩,
  ⟨3639919,3917316⟩,
  ⟨3639876,3917276⟩,
  ⟨3639833,3917237⟩,
  ⟨3639790,3917198⟩,
  ⟨3639747,3917159⟩,
  ⟨3639704,3917120⟩,
  ⟨3639661,3917081⟩,
  ⟨3639618,3917042⟩
]

theorem screenB558500Block12288_12320 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary12320 screenB558500Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12288 screenB558500Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12320_12352 : List CellEndpoint := [
  ⟨3639574,3917002⟩,
  ⟨3639531,3916963⟩,
  ⟨3639488,3916924⟩,
  ⟨3639445,3916885⟩,
  ⟨3639402,3916846⟩,
  ⟨3639359,3916807⟩,
  ⟨3639316,3916768⟩,
  ⟨3639273,3916728⟩,
  ⟨3639230,3916689⟩,
  ⟨3639187,3916650⟩,
  ⟨3639144,3916611⟩,
  ⟨3639101,3916572⟩,
  ⟨3639058,3916533⟩,
  ⟨3639015,3916494⟩,
  ⟨3638972,3916455⟩,
  ⟨3638929,3916415⟩,
  ⟨3638886,3916376⟩,
  ⟨3638843,3916337⟩,
  ⟨3638800,3916298⟩,
  ⟨3638757,3916259⟩,
  ⟨3638714,3916220⟩,
  ⟨3638671,3916181⟩,
  ⟨3638628,3916142⟩,
  ⟨3638585,3916103⟩,
  ⟨3638542,3916064⟩,
  ⟨3638499,3916025⟩,
  ⟨3638456,3915985⟩,
  ⟨3638413,3915946⟩,
  ⟨3638370,3915907⟩,
  ⟨3638327,3915868⟩,
  ⟨3638284,3915829⟩,
  ⟨3638241,3915790⟩
]

theorem screenB558500Block12320_12352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12320 screenB558500Boundary12352 screenB558500Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12320 screenB558500Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12352_12384 : List CellEndpoint := [
  ⟨3638198,3915751⟩,
  ⟨3638155,3915712⟩,
  ⟨3638112,3915673⟩,
  ⟨3638069,3915634⟩,
  ⟨3638026,3915595⟩,
  ⟨3637983,3915556⟩,
  ⟨3637940,3915517⟩,
  ⟨3637897,3915478⟩,
  ⟨3637854,3915439⟩,
  ⟨3637811,3915400⟩,
  ⟨3637768,3915361⟩,
  ⟨3637725,3915322⟩,
  ⟨3637682,3915283⟩,
  ⟨3637639,3915243⟩,
  ⟨3637596,3915204⟩,
  ⟨3637553,3915165⟩,
  ⟨3637510,3915126⟩,
  ⟨3637468,3915087⟩,
  ⟨3637425,3915048⟩,
  ⟨3637382,3915009⟩,
  ⟨3637339,3914970⟩,
  ⟨3637296,3914931⟩,
  ⟨3637253,3914892⟩,
  ⟨3637210,3914853⟩,
  ⟨3637167,3914814⟩,
  ⟨3637124,3914775⟩,
  ⟨3637081,3914736⟩,
  ⟨3637038,3914697⟩,
  ⟨3636995,3914658⟩,
  ⟨3636952,3914619⟩,
  ⟨3636910,3914580⟩,
  ⟨3636867,3914542⟩
]

theorem screenB558500Block12352_12384 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12352 screenB558500Boundary12384 screenB558500Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12352 screenB558500Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12384_12416 : List CellEndpoint := [
  ⟨3636824,3914503⟩,
  ⟨3636781,3914464⟩,
  ⟨3636738,3914425⟩,
  ⟨3636695,3914386⟩,
  ⟨3636652,3914347⟩,
  ⟨3636609,3914308⟩,
  ⟨3636566,3914269⟩,
  ⟨3636524,3914230⟩,
  ⟨3636481,3914191⟩,
  ⟨3636438,3914152⟩,
  ⟨3636395,3914113⟩,
  ⟨3636352,3914074⟩,
  ⟨3636309,3914035⟩,
  ⟨3636266,3913996⟩,
  ⟨3636224,3913957⟩,
  ⟨3636181,3913918⟩,
  ⟨3636138,3913879⟩,
  ⟨3636095,3913840⟩,
  ⟨3636052,3913802⟩,
  ⟨3636009,3913763⟩,
  ⟨3635967,3913724⟩,
  ⟨3635924,3913685⟩,
  ⟨3635881,3913646⟩,
  ⟨3635838,3913607⟩,
  ⟨3635795,3913568⟩,
  ⟨3635752,3913529⟩,
  ⟨3635710,3913490⟩,
  ⟨3635667,3913451⟩,
  ⟨3635624,3913412⟩,
  ⟨3635581,3913374⟩,
  ⟨3635538,3913335⟩,
  ⟨3635496,3913296⟩
]

theorem screenB558500Block12384_12416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12384 screenB558500Boundary12416 screenB558500Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12384 screenB558500Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12416_12448 : List CellEndpoint := [
  ⟨3635453,3913257⟩,
  ⟨3635410,3913218⟩,
  ⟨3635367,3913179⟩,
  ⟨3635324,3913140⟩,
  ⟨3635282,3913101⟩,
  ⟨3635239,3913063⟩,
  ⟨3635196,3913024⟩,
  ⟨3635153,3912985⟩,
  ⟨3635110,3912946⟩,
  ⟨3635068,3912907⟩,
  ⟨3635025,3912868⟩,
  ⟨3634982,3912829⟩,
  ⟨3634939,3912791⟩,
  ⟨3634896,3912752⟩,
  ⟨3634854,3912713⟩,
  ⟨3634811,3912674⟩,
  ⟨3634768,3912635⟩,
  ⟨3634725,3912596⟩,
  ⟨3634683,3912558⟩,
  ⟨3634640,3912519⟩,
  ⟨3634597,3912480⟩,
  ⟨3634554,3912441⟩,
  ⟨3634512,3912402⟩,
  ⟨3634469,3912363⟩,
  ⟨3634426,3912325⟩,
  ⟨3634383,3912286⟩,
  ⟨3634341,3912247⟩,
  ⟨3634298,3912208⟩,
  ⟨3634255,3912169⟩,
  ⟨3634212,3912131⟩,
  ⟨3634170,3912092⟩,
  ⟨3634127,3912053⟩
]

theorem screenB558500Block12416_12448 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12416 screenB558500Boundary12448 screenB558500Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12416 screenB558500Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12448_12480 : List CellEndpoint := [
  ⟨3634084,3912014⟩,
  ⟨3634042,3911975⟩,
  ⟨3633999,3911937⟩,
  ⟨3633956,3911898⟩,
  ⟨3633913,3911859⟩,
  ⟨3633871,3911820⟩,
  ⟨3633828,3911781⟩,
  ⟨3633785,3911743⟩,
  ⟨3633743,3911704⟩,
  ⟨3633700,3911665⟩,
  ⟨3633657,3911626⟩,
  ⟨3633615,3911588⟩,
  ⟨3633572,3911549⟩,
  ⟨3633529,3911510⟩,
  ⟨3633487,3911471⟩,
  ⟨3633444,3911433⟩,
  ⟨3633401,3911394⟩,
  ⟨3633359,3911355⟩,
  ⟨3633316,3911316⟩,
  ⟨3633273,3911278⟩,
  ⟨3633231,3911239⟩,
  ⟨3633188,3911200⟩,
  ⟨3633145,3911161⟩,
  ⟨3633103,3911123⟩,
  ⟨3633060,3911084⟩,
  ⟨3633017,3911045⟩,
  ⟨3632975,3911007⟩,
  ⟨3632932,3910968⟩,
  ⟨3632889,3910929⟩,
  ⟨3632847,3910890⟩,
  ⟨3632804,3910852⟩,
  ⟨3632761,3910813⟩
]

theorem screenB558500Block12448_12480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12448 screenB558500Boundary12480 screenB558500Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12448 screenB558500Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12480_12512 : List CellEndpoint := [
  ⟨3632719,3910774⟩,
  ⟨3632676,3910736⟩,
  ⟨3632634,3910697⟩,
  ⟨3632591,3910658⟩,
  ⟨3632548,3910619⟩,
  ⟨3632506,3910581⟩,
  ⟨3632463,3910542⟩,
  ⟨3632421,3910503⟩,
  ⟨3632378,3910465⟩,
  ⟨3632335,3910426⟩,
  ⟨3632293,3910387⟩,
  ⟨3632250,3910349⟩,
  ⟨3632208,3910310⟩,
  ⟨3632165,3910271⟩,
  ⟨3632122,3910233⟩,
  ⟨3632080,3910194⟩,
  ⟨3632037,3910155⟩,
  ⟨3631995,3910117⟩,
  ⟨3631952,3910078⟩,
  ⟨3631909,3910039⟩,
  ⟨3631867,3910001⟩,
  ⟨3631824,3909962⟩,
  ⟨3631782,3909923⟩,
  ⟨3631739,3909885⟩,
  ⟨3631697,3909846⟩,
  ⟨3631654,3909808⟩,
  ⟨3631611,3909769⟩,
  ⟨3631569,3909730⟩,
  ⟨3631526,3909692⟩,
  ⟨3631484,3909653⟩,
  ⟨3631441,3909614⟩,
  ⟨3631399,3909576⟩
]

theorem screenB558500Block12480_12512 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12480 screenB558500Boundary12512 screenB558500Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12480 screenB558500Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12512_12544 : List CellEndpoint := [
  ⟨3631356,3909537⟩,
  ⟨3631314,3909499⟩,
  ⟨3631271,3909460⟩,
  ⟨3631228,3909421⟩,
  ⟨3631186,3909383⟩,
  ⟨3631143,3909344⟩,
  ⟨3631101,3909305⟩,
  ⟨3631058,3909267⟩,
  ⟨3631016,3909228⟩,
  ⟨3630973,3909190⟩,
  ⟨3630931,3909151⟩,
  ⟨3630888,3909113⟩,
  ⟨3630846,3909074⟩,
  ⟨3630803,3909035⟩,
  ⟨3630761,3908997⟩,
  ⟨3630718,3908958⟩,
  ⟨3630676,3908920⟩,
  ⟨3630633,3908881⟩,
  ⟨3630591,3908842⟩,
  ⟨3630548,3908804⟩,
  ⟨3630506,3908765⟩,
  ⟨3630463,3908727⟩,
  ⟨3630421,3908688⟩,
  ⟨3630378,3908650⟩,
  ⟨3630336,3908611⟩,
  ⟨3630293,3908573⟩,
  ⟨3630251,3908534⟩,
  ⟨3630208,3908496⟩,
  ⟨3630166,3908457⟩,
  ⟨3630123,3908418⟩,
  ⟨3630081,3908380⟩,
  ⟨3630038,3908341⟩
]

theorem screenB558500Block12512_12544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12512 screenB558500Boundary12544 screenB558500Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12512 screenB558500Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12544_12576 : List CellEndpoint := [
  ⟨3629996,3908303⟩,
  ⟨3629954,3908264⟩,
  ⟨3629911,3908226⟩,
  ⟨3629869,3908187⟩,
  ⟨3629826,3908149⟩,
  ⟨3629784,3908110⟩,
  ⟨3629741,3908072⟩,
  ⟨3629699,3908033⟩,
  ⟨3629656,3907995⟩,
  ⟨3629614,3907956⟩,
  ⟨3629572,3907918⟩,
  ⟨3629529,3907879⟩,
  ⟨3629487,3907841⟩,
  ⟨3629444,3907802⟩,
  ⟨3629402,3907764⟩,
  ⟨3629359,3907725⟩,
  ⟨3629317,3907687⟩,
  ⟨3629275,3907648⟩,
  ⟨3629232,3907610⟩,
  ⟨3629190,3907571⟩,
  ⟨3629147,3907533⟩,
  ⟨3629105,3907494⟩,
  ⟨3629063,3907456⟩,
  ⟨3629020,3907417⟩,
  ⟨3628978,3907379⟩,
  ⟨3628935,3907340⟩,
  ⟨3628893,3907302⟩,
  ⟨3628851,3907264⟩,
  ⟨3628808,3907225⟩,
  ⟨3628766,3907187⟩,
  ⟨3628723,3907148⟩,
  ⟨3628681,3907110⟩
]

theorem screenB558500Block12544_12576 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12544 screenB558500Boundary12576 screenB558500Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12544 screenB558500Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12576_12608 : List CellEndpoint := [
  ⟨3628639,3907071⟩,
  ⟨3628596,3907033⟩,
  ⟨3628554,3906994⟩,
  ⟨3628512,3906956⟩,
  ⟨3628469,3906918⟩,
  ⟨3628427,3906879⟩,
  ⟨3628384,3906841⟩,
  ⟨3628342,3906802⟩,
  ⟨3628300,3906764⟩,
  ⟨3628257,3906725⟩,
  ⟨3628215,3906687⟩,
  ⟨3628173,3906649⟩,
  ⟨3628130,3906610⟩,
  ⟨3628088,3906572⟩,
  ⟨3628046,3906533⟩,
  ⟨3628003,3906495⟩,
  ⟨3627961,3906457⟩,
  ⟨3627919,3906418⟩,
  ⟨3627876,3906380⟩,
  ⟨3627834,3906341⟩,
  ⟨3627792,3906303⟩,
  ⟨3627749,3906265⟩,
  ⟨3627707,3906226⟩,
  ⟨3627665,3906188⟩,
  ⟨3627622,3906150⟩,
  ⟨3627580,3906111⟩,
  ⟨3627538,3906073⟩,
  ⟨3627496,3906034⟩,
  ⟨3627453,3905996⟩,
  ⟨3627411,3905958⟩,
  ⟨3627369,3905919⟩,
  ⟨3627326,3905881⟩
]

theorem screenB558500Block12576_12608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12576 screenB558500Boundary12608 screenB558500Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12576 screenB558500Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12608_12640 : List CellEndpoint := [
  ⟨3627284,3905843⟩,
  ⟨3627242,3905804⟩,
  ⟨3627200,3905766⟩,
  ⟨3627157,3905728⟩,
  ⟨3627115,3905689⟩,
  ⟨3627073,3905651⟩,
  ⟨3627030,3905613⟩,
  ⟨3626988,3905574⟩,
  ⟨3626946,3905536⟩,
  ⟨3626904,3905498⟩,
  ⟨3626861,3905459⟩,
  ⟨3626819,3905421⟩,
  ⟨3626777,3905383⟩,
  ⟨3626735,3905344⟩,
  ⟨3626692,3905306⟩,
  ⟨3626650,3905268⟩,
  ⟨3626608,3905229⟩,
  ⟨3626566,3905191⟩,
  ⟨3626523,3905153⟩,
  ⟨3626481,3905114⟩,
  ⟨3626439,3905076⟩,
  ⟨3626397,3905038⟩,
  ⟨3626354,3904999⟩,
  ⟨3626312,3904961⟩,
  ⟨3626270,3904923⟩,
  ⟨3626228,3904885⟩,
  ⟨3626186,3904846⟩,
  ⟨3626143,3904808⟩,
  ⟨3626101,3904770⟩,
  ⟨3626059,3904731⟩,
  ⟨3626017,3904693⟩,
  ⟨3625975,3904655⟩
]

theorem screenB558500Block12608_12640 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12608 screenB558500Boundary12640 screenB558500Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12608 screenB558500Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12640_12672 : List CellEndpoint := [
  ⟨3625932,3904617⟩,
  ⟨3625890,3904578⟩,
  ⟨3625848,3904540⟩,
  ⟨3625806,3904502⟩,
  ⟨3625764,3904464⟩,
  ⟨3625721,3904425⟩,
  ⟨3625679,3904387⟩,
  ⟨3625637,3904349⟩,
  ⟨3625595,3904311⟩,
  ⟨3625553,3904272⟩,
  ⟨3625510,3904234⟩,
  ⟨3625468,3904196⟩,
  ⟨3625426,3904158⟩,
  ⟨3625384,3904119⟩,
  ⟨3625342,3904081⟩,
  ⟨3625300,3904043⟩,
  ⟨3625257,3904005⟩,
  ⟨3625215,3903967⟩,
  ⟨3625173,3903928⟩,
  ⟨3625131,3903890⟩,
  ⟨3625089,3903852⟩,
  ⟨3625047,3903814⟩,
  ⟨3625005,3903775⟩,
  ⟨3624962,3903737⟩,
  ⟨3624920,3903699⟩,
  ⟨3624878,3903661⟩,
  ⟨3624836,3903623⟩,
  ⟨3624794,3903584⟩,
  ⟨3624752,3903546⟩,
  ⟨3624710,3903508⟩,
  ⟨3624667,3903470⟩,
  ⟨3624625,3903432⟩
]

theorem screenB558500Block12640_12672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12640 screenB558500Boundary12672 screenB558500Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12640 screenB558500Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12672_12704 : List CellEndpoint := [
  ⟨3624583,3903393⟩,
  ⟨3624541,3903355⟩,
  ⟨3624499,3903317⟩,
  ⟨3624457,3903279⟩,
  ⟨3624415,3903241⟩,
  ⟨3624373,3903203⟩,
  ⟨3624331,3903164⟩,
  ⟨3624288,3903126⟩,
  ⟨3624246,3903088⟩,
  ⟨3624204,3903050⟩,
  ⟨3624162,3903012⟩,
  ⟨3624120,3902974⟩,
  ⟨3624078,3902935⟩,
  ⟨3624036,3902897⟩,
  ⟨3623994,3902859⟩,
  ⟨3623952,3902821⟩,
  ⟨3623910,3902783⟩,
  ⟨3623868,3902745⟩,
  ⟨3623825,3902707⟩,
  ⟨3623783,3902669⟩,
  ⟨3623741,3902630⟩,
  ⟨3623699,3902592⟩,
  ⟨3623657,3902554⟩,
  ⟨3623615,3902516⟩,
  ⟨3623573,3902478⟩,
  ⟨3623531,3902440⟩,
  ⟨3623489,3902402⟩,
  ⟨3623447,3902364⟩,
  ⟨3623405,3902325⟩,
  ⟨3623363,3902287⟩,
  ⟨3623321,3902249⟩,
  ⟨3623279,3902211⟩
]

theorem screenB558500Block12672_12704 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12672 screenB558500Boundary12704 screenB558500Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12672 screenB558500Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12704_12736 : List CellEndpoint := [
  ⟨3623237,3902173⟩,
  ⟨3623195,3902135⟩,
  ⟨3623153,3902097⟩,
  ⟨3623111,3902059⟩,
  ⟨3623069,3902021⟩,
  ⟨3623027,3901983⟩,
  ⟨3622985,3901945⟩,
  ⟨3622943,3901906⟩,
  ⟨3622900,3901868⟩,
  ⟨3622858,3901830⟩,
  ⟨3622816,3901792⟩,
  ⟨3622774,3901754⟩,
  ⟨3622732,3901716⟩,
  ⟨3622690,3901678⟩,
  ⟨3622648,3901640⟩,
  ⟨3622606,3901602⟩,
  ⟨3622564,3901564⟩,
  ⟨3622522,3901526⟩,
  ⟨3622480,3901488⟩,
  ⟨3622438,3901450⟩,
  ⟨3622396,3901412⟩,
  ⟨3622355,3901374⟩,
  ⟨3622313,3901336⟩,
  ⟨3622271,3901298⟩,
  ⟨3622229,3901259⟩,
  ⟨3622187,3901221⟩,
  ⟨3622145,3901183⟩,
  ⟨3622103,3901145⟩,
  ⟨3622061,3901107⟩,
  ⟨3622019,3901069⟩,
  ⟨3621977,3901031⟩,
  ⟨3621935,3900993⟩
]

theorem screenB558500Block12704_12736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12704 screenB558500Boundary12736 screenB558500Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12704 screenB558500Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12736_12768 : List CellEndpoint := [
  ⟨3621893,3900955⟩,
  ⟨3621851,3900917⟩,
  ⟨3621809,3900879⟩,
  ⟨3621767,3900841⟩,
  ⟨3621725,3900803⟩,
  ⟨3621683,3900765⟩,
  ⟨3621641,3900727⟩,
  ⟨3621599,3900689⟩,
  ⟨3621557,3900651⟩,
  ⟨3621515,3900613⟩,
  ⟨3621474,3900575⟩,
  ⟨3621432,3900537⟩,
  ⟨3621390,3900499⟩,
  ⟨3621348,3900461⟩,
  ⟨3621306,3900423⟩,
  ⟨3621264,3900385⟩,
  ⟨3621222,3900347⟩,
  ⟨3621180,3900309⟩,
  ⟨3621138,3900272⟩,
  ⟨3621096,3900234⟩,
  ⟨3621054,3900196⟩,
  ⟨3621012,3900158⟩,
  ⟨3620971,3900120⟩,
  ⟨3620929,3900082⟩,
  ⟨3620887,3900044⟩,
  ⟨3620845,3900006⟩,
  ⟨3620803,3899968⟩,
  ⟨3620761,3899930⟩,
  ⟨3620719,3899892⟩,
  ⟨3620677,3899854⟩,
  ⟨3620635,3899816⟩,
  ⟨3620594,3899778⟩
]

theorem screenB558500Block12736_12768 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12736 screenB558500Boundary12768 screenB558500Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12736 screenB558500Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12768_12800 : List CellEndpoint := [
  ⟨3620552,3899740⟩,
  ⟨3620510,3899702⟩,
  ⟨3620468,3899664⟩,
  ⟨3620426,3899627⟩,
  ⟨3620384,3899589⟩,
  ⟨3620342,3899551⟩,
  ⟨3620301,3899513⟩,
  ⟨3620259,3899475⟩,
  ⟨3620217,3899437⟩,
  ⟨3620175,3899399⟩,
  ⟨3620133,3899361⟩,
  ⟨3620091,3899323⟩,
  ⟨3620049,3899285⟩,
  ⟨3620008,3899247⟩,
  ⟨3619966,3899210⟩,
  ⟨3619924,3899172⟩,
  ⟨3619882,3899134⟩,
  ⟨3619840,3899096⟩,
  ⟨3619798,3899058⟩,
  ⟨3619757,3899020⟩,
  ⟨3619715,3898982⟩,
  ⟨3619673,3898944⟩,
  ⟨3619631,3898907⟩,
  ⟨3619589,3898869⟩,
  ⟨3619548,3898831⟩,
  ⟨3619506,3898793⟩,
  ⟨3619464,3898755⟩,
  ⟨3619422,3898717⟩,
  ⟨3619380,3898679⟩,
  ⟨3619339,3898642⟩,
  ⟨3619297,3898604⟩,
  ⟨3619255,3898566⟩
]

theorem screenB558500Block12768_12800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12768 screenB558500Boundary12800 screenB558500Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12768 screenB558500Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12800_12832 : List CellEndpoint := [
  ⟨3619213,3898528⟩,
  ⟨3619171,3898490⟩,
  ⟨3619130,3898452⟩,
  ⟨3619088,3898414⟩,
  ⟨3619046,3898377⟩,
  ⟨3619004,3898339⟩,
  ⟨3618963,3898301⟩,
  ⟨3618921,3898263⟩,
  ⟨3618879,3898225⟩,
  ⟨3618837,3898188⟩,
  ⟨3618796,3898150⟩,
  ⟨3618754,3898112⟩,
  ⟨3618712,3898074⟩,
  ⟨3618670,3898036⟩,
  ⟨3618629,3897998⟩,
  ⟨3618587,3897961⟩,
  ⟨3618545,3897923⟩,
  ⟨3618503,3897885⟩,
  ⟨3618462,3897847⟩,
  ⟨3618420,3897809⟩,
  ⟨3618378,3897772⟩,
  ⟨3618336,3897734⟩,
  ⟨3618295,3897696⟩,
  ⟨3618253,3897658⟩,
  ⟨3618211,3897621⟩,
  ⟨3618170,3897583⟩,
  ⟨3618128,3897545⟩,
  ⟨3618086,3897507⟩,
  ⟨3618044,3897469⟩,
  ⟨3618003,3897432⟩,
  ⟨3617961,3897394⟩,
  ⟨3617919,3897356⟩
]

theorem screenB558500Block12800_12832 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12800 screenB558500Boundary12832 screenB558500Rows12800_12832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12800 screenB558500Rows12800_12832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12832_12864 : List CellEndpoint := [
  ⟨3617878,3897318⟩,
  ⟨3617836,3897281⟩,
  ⟨3617794,3897243⟩,
  ⟨3617752,3897205⟩,
  ⟨3617711,3897167⟩,
  ⟨3617669,3897130⟩,
  ⟨3617627,3897092⟩,
  ⟨3617586,3897054⟩,
  ⟨3617544,3897016⟩,
  ⟨3617502,3896979⟩,
  ⟨3617461,3896941⟩,
  ⟨3617419,3896903⟩,
  ⟨3617377,3896865⟩,
  ⟨3617336,3896828⟩,
  ⟨3617294,3896790⟩,
  ⟨3617252,3896752⟩,
  ⟨3617211,3896715⟩,
  ⟨3617169,3896677⟩,
  ⟨3617127,3896639⟩,
  ⟨3617086,3896601⟩,
  ⟨3617044,3896564⟩,
  ⟨3617002,3896526⟩,
  ⟨3616961,3896488⟩,
  ⟨3616919,3896451⟩,
  ⟨3616877,3896413⟩,
  ⟨3616836,3896375⟩,
  ⟨3616794,3896338⟩,
  ⟨3616752,3896300⟩,
  ⟨3616711,3896262⟩,
  ⟨3616669,3896224⟩,
  ⟨3616628,3896187⟩,
  ⟨3616586,3896149⟩
]

theorem screenB558500Block12832_12864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12832 screenB558500Boundary12864 screenB558500Rows12832_12864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12832 screenB558500Rows12832_12864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12864_12896 : List CellEndpoint := [
  ⟨3616544,3896111⟩,
  ⟨3616503,3896074⟩,
  ⟨3616461,3896036⟩,
  ⟨3616419,3895998⟩,
  ⟨3616378,3895961⟩,
  ⟨3616336,3895923⟩,
  ⟨3616295,3895885⟩,
  ⟨3616253,3895848⟩,
  ⟨3616211,3895810⟩,
  ⟨3616170,3895772⟩,
  ⟨3616128,3895735⟩,
  ⟨3616087,3895697⟩,
  ⟨3616045,3895660⟩,
  ⟨3616003,3895622⟩,
  ⟨3615962,3895584⟩,
  ⟨3615920,3895547⟩,
  ⟨3615879,3895509⟩,
  ⟨3615837,3895471⟩,
  ⟨3615795,3895434⟩,
  ⟨3615754,3895396⟩,
  ⟨3615712,3895358⟩,
  ⟨3615671,3895321⟩,
  ⟨3615629,3895283⟩,
  ⟨3615588,3895246⟩,
  ⟨3615546,3895208⟩,
  ⟨3615504,3895170⟩,
  ⟨3615463,3895133⟩,
  ⟨3615421,3895095⟩,
  ⟨3615380,3895058⟩,
  ⟨3615338,3895020⟩,
  ⟨3615297,3894982⟩,
  ⟨3615255,3894945⟩
]

theorem screenB558500Block12864_12896 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12864 screenB558500Boundary12896 screenB558500Rows12864_12896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12864 screenB558500Rows12864_12896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12896_12928 : List CellEndpoint := [
  ⟨3615214,3894907⟩,
  ⟨3615172,3894870⟩,
  ⟨3615130,3894832⟩,
  ⟨3615089,3894794⟩,
  ⟨3615047,3894757⟩,
  ⟨3615006,3894719⟩,
  ⟨3614964,3894682⟩,
  ⟨3614923,3894644⟩,
  ⟨3614881,3894607⟩,
  ⟨3614840,3894569⟩,
  ⟨3614798,3894531⟩,
  ⟨3614757,3894494⟩,
  ⟨3614715,3894456⟩,
  ⟨3614674,3894419⟩,
  ⟨3614632,3894381⟩,
  ⟨3614591,3894344⟩,
  ⟨3614549,3894306⟩,
  ⟨3614508,3894268⟩,
  ⟨3614466,3894231⟩,
  ⟨3614425,3894193⟩,
  ⟨3614383,3894156⟩,
  ⟨3614342,3894118⟩,
  ⟨3614300,3894081⟩,
  ⟨3614259,3894043⟩,
  ⟨3614217,3894006⟩,
  ⟨3614176,3893968⟩,
  ⟨3614134,3893931⟩,
  ⟨3614093,3893893⟩,
  ⟨3614051,3893856⟩,
  ⟨3614010,3893818⟩,
  ⟨3613968,3893781⟩,
  ⟨3613927,3893743⟩
]

theorem screenB558500Block12896_12928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12896 screenB558500Boundary12928 screenB558500Rows12896_12928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12896 screenB558500Rows12896_12928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12928_12960 : List CellEndpoint := [
  ⟨3613885,3893706⟩,
  ⟨3613844,3893668⟩,
  ⟨3613803,3893631⟩,
  ⟨3613761,3893593⟩,
  ⟨3613720,3893556⟩,
  ⟨3613678,3893518⟩,
  ⟨3613637,3893481⟩,
  ⟨3613595,3893443⟩,
  ⟨3613554,3893406⟩,
  ⟨3613512,3893368⟩,
  ⟨3613471,3893331⟩,
  ⟨3613430,3893293⟩,
  ⟨3613388,3893256⟩,
  ⟨3613347,3893218⟩,
  ⟨3613305,3893181⟩,
  ⟨3613264,3893143⟩,
  ⟨3613223,3893106⟩,
  ⟨3613181,3893068⟩,
  ⟨3613140,3893031⟩,
  ⟨3613098,3892993⟩,
  ⟨3613057,3892956⟩,
  ⟨3613015,3892918⟩,
  ⟨3612974,3892881⟩,
  ⟨3612933,3892844⟩,
  ⟨3612891,3892806⟩,
  ⟨3612850,3892769⟩,
  ⟨3612808,3892731⟩,
  ⟨3612767,3892694⟩,
  ⟨3612726,3892656⟩,
  ⟨3612684,3892619⟩,
  ⟨3612643,3892581⟩,
  ⟨3612602,3892544⟩
]

theorem screenB558500Block12928_12960 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12928 screenB558500Boundary12960 screenB558500Rows12928_12960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12928 screenB558500Rows12928_12960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12960_12992 : List CellEndpoint := [
  ⟨3612560,3892507⟩,
  ⟨3612519,3892469⟩,
  ⟨3612477,3892432⟩,
  ⟨3612436,3892394⟩,
  ⟨3612395,3892357⟩,
  ⟨3612353,3892319⟩,
  ⟨3612312,3892282⟩,
  ⟨3612271,3892245⟩,
  ⟨3612229,3892207⟩,
  ⟨3612188,3892170⟩,
  ⟨3612147,3892132⟩,
  ⟨3612105,3892095⟩,
  ⟨3612064,3892058⟩,
  ⟨3612023,3892020⟩,
  ⟨3611981,3891983⟩,
  ⟨3611940,3891945⟩,
  ⟨3611899,3891908⟩,
  ⟨3611857,3891871⟩,
  ⟨3611816,3891833⟩,
  ⟨3611775,3891796⟩,
  ⟨3611733,3891759⟩,
  ⟨3611692,3891721⟩,
  ⟨3611651,3891684⟩,
  ⟨3611609,3891646⟩,
  ⟨3611568,3891609⟩,
  ⟨3611527,3891572⟩,
  ⟨3611485,3891534⟩,
  ⟨3611444,3891497⟩,
  ⟨3611403,3891460⟩,
  ⟨3611361,3891422⟩,
  ⟨3611320,3891385⟩,
  ⟨3611279,3891348⟩
]

theorem screenB558500Block12960_12992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12960 screenB558500Boundary12992 screenB558500Rows12960_12992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12960 screenB558500Rows12960_12992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12992_13024 : List CellEndpoint := [
  ⟨3611238,3891310⟩,
  ⟨3611196,3891273⟩,
  ⟨3611155,3891236⟩,
  ⟨3611114,3891198⟩,
  ⟨3611072,3891161⟩,
  ⟨3611031,3891124⟩,
  ⟨3610990,3891086⟩,
  ⟨3610948,3891049⟩,
  ⟨3610907,3891012⟩,
  ⟨3610866,3890974⟩,
  ⟨3610825,3890937⟩,
  ⟨3610783,3890900⟩,
  ⟨3610742,3890862⟩,
  ⟨3610701,3890825⟩,
  ⟨3610659,3890788⟩,
  ⟨3610618,3890750⟩,
  ⟨3610577,3890713⟩,
  ⟨3610536,3890676⟩,
  ⟨3610494,3890638⟩,
  ⟨3610453,3890601⟩,
  ⟨3610412,3890564⟩,
  ⟨3610371,3890527⟩,
  ⟨3610329,3890489⟩,
  ⟨3610288,3890452⟩,
  ⟨3610247,3890415⟩,
  ⟨3610206,3890377⟩,
  ⟨3610164,3890340⟩,
  ⟨3610123,3890303⟩,
  ⟨3610082,3890266⟩,
  ⟨3610041,3890228⟩,
  ⟨3609999,3890191⟩,
  ⟨3609958,3890154⟩
]

theorem screenB558500Block12992_13024 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12992 screenB558500Boundary13024 screenB558500Rows12992_13024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 12992 screenB558500Rows12992_13024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13024_13056 : List CellEndpoint := [
  ⟨3609917,3890116⟩,
  ⟨3609876,3890079⟩,
  ⟨3609835,3890042⟩,
  ⟨3609793,3890005⟩,
  ⟨3609752,3889967⟩,
  ⟨3609711,3889930⟩,
  ⟨3609670,3889893⟩,
  ⟨3609629,3889856⟩,
  ⟨3609587,3889818⟩,
  ⟨3609546,3889781⟩,
  ⟨3609505,3889744⟩,
  ⟨3609464,3889707⟩,
  ⟨3609423,3889669⟩,
  ⟨3609381,3889632⟩,
  ⟨3609340,3889595⟩,
  ⟨3609299,3889558⟩,
  ⟨3609258,3889521⟩,
  ⟨3609217,3889483⟩,
  ⟨3609175,3889446⟩,
  ⟨3609134,3889409⟩,
  ⟨3609093,3889372⟩,
  ⟨3609052,3889334⟩,
  ⟨3609011,3889297⟩,
  ⟨3608970,3889260⟩,
  ⟨3608928,3889223⟩,
  ⟨3608887,3889186⟩,
  ⟨3608846,3889148⟩,
  ⟨3608805,3889111⟩,
  ⟨3608764,3889074⟩,
  ⟨3608723,3889037⟩,
  ⟨3608681,3889000⟩,
  ⟨3608640,3888962⟩
]

theorem screenB558500Block13024_13056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13024 screenB558500Boundary13056 screenB558500Rows13024_13056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13024 screenB558500Rows13024_13056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13056_13088 : List CellEndpoint := [
  ⟨3608599,3888925⟩,
  ⟨3608558,3888888⟩,
  ⟨3608517,3888851⟩,
  ⟨3608476,3888814⟩,
  ⟨3608435,3888777⟩,
  ⟨3608394,3888739⟩,
  ⟨3608352,3888702⟩,
  ⟨3608311,3888665⟩,
  ⟨3608270,3888628⟩,
  ⟨3608229,3888591⟩,
  ⟨3608188,3888554⟩,
  ⟨3608147,3888516⟩,
  ⟨3608106,3888479⟩,
  ⟨3608065,3888442⟩,
  ⟨3608023,3888405⟩,
  ⟨3607982,3888368⟩,
  ⟨3607941,3888331⟩,
  ⟨3607900,3888294⟩,
  ⟨3607859,3888256⟩,
  ⟨3607818,3888219⟩,
  ⟨3607777,3888182⟩,
  ⟨3607736,3888145⟩,
  ⟨3607695,3888108⟩,
  ⟨3607654,3888071⟩,
  ⟨3607613,3888034⟩,
  ⟨3607571,3887997⟩,
  ⟨3607530,3887959⟩,
  ⟨3607489,3887922⟩,
  ⟨3607448,3887885⟩,
  ⟨3607407,3887848⟩,
  ⟨3607366,3887811⟩,
  ⟨3607325,3887774⟩
]

theorem screenB558500Block13056_13088 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13056 screenB558500Boundary13088 screenB558500Rows13056_13088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13056 screenB558500Rows13056_13088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13088_13120 : List CellEndpoint := [
  ⟨3607284,3887737⟩,
  ⟨3607243,3887700⟩,
  ⟨3607202,3887663⟩,
  ⟨3607161,3887625⟩,
  ⟨3607120,3887588⟩,
  ⟨3607079,3887551⟩,
  ⟨3607038,3887514⟩,
  ⟨3606997,3887477⟩,
  ⟨3606956,3887440⟩,
  ⟨3606915,3887403⟩,
  ⟨3606874,3887366⟩,
  ⟨3606833,3887329⟩,
  ⟨3606792,3887292⟩,
  ⟨3606751,3887255⟩,
  ⟨3606710,3887218⟩,
  ⟨3606668,3887181⟩,
  ⟨3606627,3887143⟩,
  ⟨3606586,3887106⟩,
  ⟨3606545,3887069⟩,
  ⟨3606504,3887032⟩,
  ⟨3606463,3886995⟩,
  ⟨3606422,3886958⟩,
  ⟨3606381,3886921⟩,
  ⟨3606340,3886884⟩,
  ⟨3606299,3886847⟩,
  ⟨3606258,3886810⟩,
  ⟨3606217,3886773⟩,
  ⟨3606176,3886736⟩,
  ⟨3606135,3886699⟩,
  ⟨3606094,3886662⟩,
  ⟨3606054,3886625⟩,
  ⟨3606013,3886588⟩
]

theorem screenB558500Block13088_13120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13088 screenB558500Boundary13120 screenB558500Rows13088_13120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13088 screenB558500Rows13088_13120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13120_13152 : List CellEndpoint := [
  ⟨3605972,3886551⟩,
  ⟨3605931,3886514⟩,
  ⟨3605890,3886477⟩,
  ⟨3605849,3886440⟩,
  ⟨3605808,3886403⟩,
  ⟨3605767,3886366⟩,
  ⟨3605726,3886329⟩,
  ⟨3605685,3886292⟩,
  ⟨3605644,3886255⟩,
  ⟨3605603,3886218⟩,
  ⟨3605562,3886181⟩,
  ⟨3605521,3886144⟩,
  ⟨3605480,3886107⟩,
  ⟨3605439,3886070⟩,
  ⟨3605398,3886033⟩,
  ⟨3605357,3885996⟩,
  ⟨3605316,3885959⟩,
  ⟨3605275,3885922⟩,
  ⟨3605234,3885885⟩,
  ⟨3605193,3885848⟩,
  ⟨3605152,3885811⟩,
  ⟨3605111,3885774⟩,
  ⟨3605071,3885737⟩,
  ⟨3605030,3885700⟩,
  ⟨3604989,3885663⟩,
  ⟨3604948,3885626⟩,
  ⟨3604907,3885589⟩,
  ⟨3604866,3885552⟩,
  ⟨3604825,3885515⟩,
  ⟨3604784,3885478⟩,
  ⟨3604743,3885441⟩,
  ⟨3604702,3885404⟩
]

theorem screenB558500Block13120_13152 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13120 screenB558500Boundary13152 screenB558500Rows13120_13152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13120 screenB558500Rows13120_13152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13152_13184 : List CellEndpoint := [
  ⟨3604661,3885367⟩,
  ⟨3604620,3885330⟩,
  ⟨3604580,3885293⟩,
  ⟨3604539,3885257⟩,
  ⟨3604498,3885220⟩,
  ⟨3604457,3885183⟩,
  ⟨3604416,3885146⟩,
  ⟨3604375,3885109⟩,
  ⟨3604334,3885072⟩,
  ⟨3604293,3885035⟩,
  ⟨3604252,3884998⟩,
  ⟨3604212,3884961⟩,
  ⟨3604171,3884924⟩,
  ⟨3604130,3884887⟩,
  ⟨3604089,3884850⟩,
  ⟨3604048,3884814⟩,
  ⟨3604007,3884777⟩,
  ⟨3603966,3884740⟩,
  ⟨3603925,3884703⟩,
  ⟨3603885,3884666⟩,
  ⟨3603844,3884629⟩,
  ⟨3603803,3884592⟩,
  ⟨3603762,3884555⟩,
  ⟨3603721,3884518⟩,
  ⟨3603680,3884481⟩,
  ⟨3603639,3884445⟩,
  ⟨3603599,3884408⟩,
  ⟨3603558,3884371⟩,
  ⟨3603517,3884334⟩,
  ⟨3603476,3884297⟩,
  ⟨3603435,3884260⟩,
  ⟨3603394,3884223⟩
]

theorem screenB558500Block13152_13184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13152 screenB558500Boundary13184 screenB558500Rows13152_13184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13152 screenB558500Rows13152_13184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13184_13216 : List CellEndpoint := [
  ⟨3603354,3884187⟩,
  ⟨3603313,3884150⟩,
  ⟨3603272,3884113⟩,
  ⟨3603231,3884076⟩,
  ⟨3603190,3884039⟩,
  ⟨3603149,3884002⟩,
  ⟨3603109,3883965⟩,
  ⟨3603068,3883929⟩,
  ⟨3603027,3883892⟩,
  ⟨3602986,3883855⟩,
  ⟨3602945,3883818⟩,
  ⟨3602905,3883781⟩,
  ⟨3602864,3883744⟩,
  ⟨3602823,3883708⟩,
  ⟨3602782,3883671⟩,
  ⟨3602741,3883634⟩,
  ⟨3602701,3883597⟩,
  ⟨3602660,3883560⟩,
  ⟨3602619,3883523⟩,
  ⟨3602578,3883487⟩,
  ⟨3602538,3883450⟩,
  ⟨3602497,3883413⟩,
  ⟨3602456,3883376⟩,
  ⟨3602415,3883339⟩,
  ⟨3602374,3883303⟩,
  ⟨3602334,3883266⟩,
  ⟨3602293,3883229⟩,
  ⟨3602252,3883192⟩,
  ⟨3602211,3883155⟩,
  ⟨3602171,3883119⟩,
  ⟨3602130,3883082⟩,
  ⟨3602089,3883045⟩
]

theorem screenB558500Block13184_13216 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13184 screenB558500Boundary13216 screenB558500Rows13184_13216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13184 screenB558500Rows13184_13216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13216_13248 : List CellEndpoint := [
  ⟨3602048,3883008⟩,
  ⟨3602008,3882971⟩,
  ⟨3601967,3882935⟩,
  ⟨3601926,3882898⟩,
  ⟨3601885,3882861⟩,
  ⟨3601845,3882824⟩,
  ⟨3601804,3882788⟩,
  ⟨3601763,3882751⟩,
  ⟨3601723,3882714⟩,
  ⟨3601682,3882677⟩,
  ⟨3601641,3882640⟩,
  ⟨3601600,3882604⟩,
  ⟨3601560,3882567⟩,
  ⟨3601519,3882530⟩,
  ⟨3601478,3882493⟩,
  ⟨3601438,3882457⟩,
  ⟨3601397,3882420⟩,
  ⟨3601356,3882383⟩,
  ⟨3601315,3882347⟩,
  ⟨3601275,3882310⟩,
  ⟨3601234,3882273⟩,
  ⟨3601193,3882236⟩,
  ⟨3601153,3882200⟩,
  ⟨3601112,3882163⟩,
  ⟨3601071,3882126⟩,
  ⟨3601031,3882089⟩,
  ⟨3600990,3882053⟩,
  ⟨3600949,3882016⟩,
  ⟨3600909,3881979⟩,
  ⟨3600868,3881943⟩,
  ⟨3600827,3881906⟩,
  ⟨3600787,3881869⟩
]

theorem screenB558500Block13216_13248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13216 screenB558500Boundary13248 screenB558500Rows13216_13248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13216 screenB558500Rows13216_13248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13248_13280 : List CellEndpoint := [
  ⟨3600746,3881832⟩,
  ⟨3600705,3881796⟩,
  ⟨3600665,3881759⟩,
  ⟨3600624,3881722⟩,
  ⟨3600583,3881686⟩,
  ⟨3600543,3881649⟩,
  ⟨3600502,3881612⟩,
  ⟨3600461,3881576⟩,
  ⟨3600421,3881539⟩,
  ⟨3600380,3881502⟩,
  ⟨3600339,3881465⟩,
  ⟨3600299,3881429⟩,
  ⟨3600258,3881392⟩,
  ⟨3600217,3881355⟩,
  ⟨3600177,3881319⟩,
  ⟨3600136,3881282⟩,
  ⟨3600095,3881245⟩,
  ⟨3600055,3881209⟩,
  ⟨3600014,3881172⟩,
  ⟨3599974,3881135⟩,
  ⟨3599933,3881099⟩,
  ⟨3599892,3881062⟩,
  ⟨3599852,3881026⟩,
  ⟨3599811,3880989⟩,
  ⟨3599770,3880952⟩,
  ⟨3599730,3880916⟩,
  ⟨3599689,3880879⟩,
  ⟨3599649,3880842⟩,
  ⟨3599608,3880806⟩,
  ⟨3599567,3880769⟩,
  ⟨3599527,3880732⟩,
  ⟨3599486,3880696⟩
]

theorem screenB558500Block13248_13280 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13248 screenB558500Boundary13280 screenB558500Rows13248_13280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13248 screenB558500Rows13248_13280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows13280_13312 : List CellEndpoint := [
  ⟨3599446,3880659⟩,
  ⟨3599405,3880623⟩,
  ⟨3599364,3880586⟩,
  ⟨3599324,3880549⟩,
  ⟨3599283,3880513⟩,
  ⟨3599243,3880476⟩,
  ⟨3599202,3880439⟩,
  ⟨3599161,3880403⟩,
  ⟨3599121,3880366⟩,
  ⟨3599080,3880330⟩,
  ⟨3599040,3880293⟩,
  ⟨3598999,3880256⟩,
  ⟨3598959,3880220⟩,
  ⟨3598918,3880183⟩,
  ⟨3598878,3880147⟩,
  ⟨3598837,3880110⟩,
  ⟨3598796,3880073⟩,
  ⟨3598756,3880037⟩,
  ⟨3598715,3880000⟩,
  ⟨3598675,3879964⟩,
  ⟨3598634,3879927⟩,
  ⟨3598594,3879891⟩,
  ⟨3598553,3879854⟩,
  ⟨3598513,3879817⟩,
  ⟨3598472,3879781⟩,
  ⟨3598432,3879744⟩,
  ⟨3598391,3879708⟩,
  ⟨3598350,3879671⟩,
  ⟨3598310,3879635⟩,
  ⟨3598269,3879598⟩,
  ⟨3598229,3879561⟩,
  ⟨3598188,3879525⟩
]

theorem screenB558500Block13280_13312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13280 screenB558500Boundary13312 screenB558500Rows13280_13312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 457000 200 184 2200000 13280 screenB558500Rows13280_13312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB558500Rows12288_12352 : List CellEndpoint := screenB558500Rows12288_12320++screenB558500Rows12320_12352
theorem screenB558500Block12288_12352 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary12352 screenB558500Rows12288_12352 :=
  screenB558500Block12288_12320.append screenB558500Block12320_12352

def screenB558500Rows12352_12416 : List CellEndpoint := screenB558500Rows12352_12384++screenB558500Rows12384_12416
theorem screenB558500Block12352_12416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12352 screenB558500Boundary12416 screenB558500Rows12352_12416 :=
  screenB558500Block12352_12384.append screenB558500Block12384_12416

def screenB558500Rows12288_12416 : List CellEndpoint := screenB558500Rows12288_12352++screenB558500Rows12352_12416
theorem screenB558500Block12288_12416 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary12416 screenB558500Rows12288_12416 :=
  screenB558500Block12288_12352.append screenB558500Block12352_12416

def screenB558500Rows12416_12480 : List CellEndpoint := screenB558500Rows12416_12448++screenB558500Rows12448_12480
theorem screenB558500Block12416_12480 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12416 screenB558500Boundary12480 screenB558500Rows12416_12480 :=
  screenB558500Block12416_12448.append screenB558500Block12448_12480

def screenB558500Rows12480_12544 : List CellEndpoint := screenB558500Rows12480_12512++screenB558500Rows12512_12544
theorem screenB558500Block12480_12544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12480 screenB558500Boundary12544 screenB558500Rows12480_12544 :=
  screenB558500Block12480_12512.append screenB558500Block12512_12544

def screenB558500Rows12416_12544 : List CellEndpoint := screenB558500Rows12416_12480++screenB558500Rows12480_12544
theorem screenB558500Block12416_12544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12416 screenB558500Boundary12544 screenB558500Rows12416_12544 :=
  screenB558500Block12416_12480.append screenB558500Block12480_12544

def screenB558500Rows12288_12544 : List CellEndpoint := screenB558500Rows12288_12416++screenB558500Rows12416_12544
theorem screenB558500Block12288_12544 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary12544 screenB558500Rows12288_12544 :=
  screenB558500Block12288_12416.append screenB558500Block12416_12544

def screenB558500Rows12544_12608 : List CellEndpoint := screenB558500Rows12544_12576++screenB558500Rows12576_12608
theorem screenB558500Block12544_12608 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12544 screenB558500Boundary12608 screenB558500Rows12544_12608 :=
  screenB558500Block12544_12576.append screenB558500Block12576_12608

def screenB558500Rows12608_12672 : List CellEndpoint := screenB558500Rows12608_12640++screenB558500Rows12640_12672
theorem screenB558500Block12608_12672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12608 screenB558500Boundary12672 screenB558500Rows12608_12672 :=
  screenB558500Block12608_12640.append screenB558500Block12640_12672

def screenB558500Rows12544_12672 : List CellEndpoint := screenB558500Rows12544_12608++screenB558500Rows12608_12672
theorem screenB558500Block12544_12672 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12544 screenB558500Boundary12672 screenB558500Rows12544_12672 :=
  screenB558500Block12544_12608.append screenB558500Block12608_12672

def screenB558500Rows12672_12736 : List CellEndpoint := screenB558500Rows12672_12704++screenB558500Rows12704_12736
theorem screenB558500Block12672_12736 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12672 screenB558500Boundary12736 screenB558500Rows12672_12736 :=
  screenB558500Block12672_12704.append screenB558500Block12704_12736

def screenB558500Rows12736_12800 : List CellEndpoint := screenB558500Rows12736_12768++screenB558500Rows12768_12800
theorem screenB558500Block12736_12800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12736 screenB558500Boundary12800 screenB558500Rows12736_12800 :=
  screenB558500Block12736_12768.append screenB558500Block12768_12800

def screenB558500Rows12672_12800 : List CellEndpoint := screenB558500Rows12672_12736++screenB558500Rows12736_12800
theorem screenB558500Block12672_12800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12672 screenB558500Boundary12800 screenB558500Rows12672_12800 :=
  screenB558500Block12672_12736.append screenB558500Block12736_12800

def screenB558500Rows12544_12800 : List CellEndpoint := screenB558500Rows12544_12672++screenB558500Rows12672_12800
theorem screenB558500Block12544_12800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12544 screenB558500Boundary12800 screenB558500Rows12544_12800 :=
  screenB558500Block12544_12672.append screenB558500Block12672_12800

def screenB558500Rows12288_12800 : List CellEndpoint := screenB558500Rows12288_12544++screenB558500Rows12544_12800
theorem screenB558500Block12288_12800 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary12800 screenB558500Rows12288_12800 :=
  screenB558500Block12288_12544.append screenB558500Block12544_12800

def screenB558500Rows12800_12864 : List CellEndpoint := screenB558500Rows12800_12832++screenB558500Rows12832_12864
theorem screenB558500Block12800_12864 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12800 screenB558500Boundary12864 screenB558500Rows12800_12864 :=
  screenB558500Block12800_12832.append screenB558500Block12832_12864

def screenB558500Rows12864_12928 : List CellEndpoint := screenB558500Rows12864_12896++screenB558500Rows12896_12928
theorem screenB558500Block12864_12928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12864 screenB558500Boundary12928 screenB558500Rows12864_12928 :=
  screenB558500Block12864_12896.append screenB558500Block12896_12928

def screenB558500Rows12800_12928 : List CellEndpoint := screenB558500Rows12800_12864++screenB558500Rows12864_12928
theorem screenB558500Block12800_12928 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12800 screenB558500Boundary12928 screenB558500Rows12800_12928 :=
  screenB558500Block12800_12864.append screenB558500Block12864_12928

def screenB558500Rows12928_12992 : List CellEndpoint := screenB558500Rows12928_12960++screenB558500Rows12960_12992
theorem screenB558500Block12928_12992 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12928 screenB558500Boundary12992 screenB558500Rows12928_12992 :=
  screenB558500Block12928_12960.append screenB558500Block12960_12992

def screenB558500Rows12992_13056 : List CellEndpoint := screenB558500Rows12992_13024++screenB558500Rows13024_13056
theorem screenB558500Block12992_13056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12992 screenB558500Boundary13056 screenB558500Rows12992_13056 :=
  screenB558500Block12992_13024.append screenB558500Block13024_13056

def screenB558500Rows12928_13056 : List CellEndpoint := screenB558500Rows12928_12992++screenB558500Rows12992_13056
theorem screenB558500Block12928_13056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12928 screenB558500Boundary13056 screenB558500Rows12928_13056 :=
  screenB558500Block12928_12992.append screenB558500Block12992_13056

def screenB558500Rows12800_13056 : List CellEndpoint := screenB558500Rows12800_12928++screenB558500Rows12928_13056
theorem screenB558500Block12800_13056 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12800 screenB558500Boundary13056 screenB558500Rows12800_13056 :=
  screenB558500Block12800_12928.append screenB558500Block12928_13056

def screenB558500Rows13056_13120 : List CellEndpoint := screenB558500Rows13056_13088++screenB558500Rows13088_13120
theorem screenB558500Block13056_13120 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13056 screenB558500Boundary13120 screenB558500Rows13056_13120 :=
  screenB558500Block13056_13088.append screenB558500Block13088_13120

def screenB558500Rows13120_13184 : List CellEndpoint := screenB558500Rows13120_13152++screenB558500Rows13152_13184
theorem screenB558500Block13120_13184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13120 screenB558500Boundary13184 screenB558500Rows13120_13184 :=
  screenB558500Block13120_13152.append screenB558500Block13152_13184

def screenB558500Rows13056_13184 : List CellEndpoint := screenB558500Rows13056_13120++screenB558500Rows13120_13184
theorem screenB558500Block13056_13184 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13056 screenB558500Boundary13184 screenB558500Rows13056_13184 :=
  screenB558500Block13056_13120.append screenB558500Block13120_13184

def screenB558500Rows13184_13248 : List CellEndpoint := screenB558500Rows13184_13216++screenB558500Rows13216_13248
theorem screenB558500Block13184_13248 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13184 screenB558500Boundary13248 screenB558500Rows13184_13248 :=
  screenB558500Block13184_13216.append screenB558500Block13216_13248

def screenB558500Rows13248_13312 : List CellEndpoint := screenB558500Rows13248_13280++screenB558500Rows13280_13312
theorem screenB558500Block13248_13312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13248 screenB558500Boundary13312 screenB558500Rows13248_13312 :=
  screenB558500Block13248_13280.append screenB558500Block13280_13312

def screenB558500Rows13184_13312 : List CellEndpoint := screenB558500Rows13184_13248++screenB558500Rows13248_13312
theorem screenB558500Block13184_13312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13184 screenB558500Boundary13312 screenB558500Rows13184_13312 :=
  screenB558500Block13184_13248.append screenB558500Block13248_13312

def screenB558500Rows13056_13312 : List CellEndpoint := screenB558500Rows13056_13184++screenB558500Rows13184_13312
theorem screenB558500Block13056_13312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary13056 screenB558500Boundary13312 screenB558500Rows13056_13312 :=
  screenB558500Block13056_13184.append screenB558500Block13184_13312

def screenB558500Rows12800_13312 : List CellEndpoint := screenB558500Rows12800_13056++screenB558500Rows13056_13312
theorem screenB558500Block12800_13312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12800 screenB558500Boundary13312 screenB558500Rows12800_13312 :=
  screenB558500Block12800_13056.append screenB558500Block13056_13312

def screenB558500Rows12288_13312 : List CellEndpoint := screenB558500Rows12288_12800++screenB558500Rows12800_13312
theorem screenB558500Block12288_13312 : GridCertificateBlock screenB558500Parameters screenB558500Boundary12288 screenB558500Boundary13312 screenB558500Rows12288_13312 :=
  screenB558500Block12288_12800.append screenB558500Block12800_13312

end V8.RealModel.ScreenGrid
