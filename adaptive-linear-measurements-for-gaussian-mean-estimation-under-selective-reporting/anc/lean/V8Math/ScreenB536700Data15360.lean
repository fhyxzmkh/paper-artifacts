import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows15360_15392 : List CellEndpoint := [
  ⟨3508537,3799350⟩,
  ⟨3508501,3799317⟩,
  ⟨3508465,3799285⟩,
  ⟨3508428,3799253⟩,
  ⟨3508392,3799221⟩,
  ⟨3508355,3799188⟩,
  ⟨3508319,3799156⟩,
  ⟨3508283,3799124⟩,
  ⟨3508246,3799092⟩,
  ⟨3508210,3799059⟩,
  ⟨3508174,3799027⟩,
  ⟨3508137,3798995⟩,
  ⟨3508101,3798963⟩,
  ⟨3508064,3798930⟩,
  ⟨3508028,3798898⟩,
  ⟨3507992,3798866⟩,
  ⟨3507955,3798834⟩,
  ⟨3507919,3798801⟩,
  ⟨3507883,3798769⟩,
  ⟨3507846,3798737⟩,
  ⟨3507810,3798705⟩,
  ⟨3507773,3798672⟩,
  ⟨3507737,3798640⟩,
  ⟨3507701,3798608⟩,
  ⟨3507664,3798576⟩,
  ⟨3507628,3798543⟩,
  ⟨3507592,3798511⟩,
  ⟨3507555,3798479⟩,
  ⟨3507519,3798447⟩,
  ⟨3507483,3798415⟩,
  ⟨3507446,3798382⟩,
  ⟨3507410,3798350⟩
]

theorem screenB536700Block15360_15392 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15360 screenB536700Boundary15392 screenB536700Rows15360_15392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15360 screenB536700Rows15360_15392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15392_15424 : List CellEndpoint := [
  ⟨3507374,3798318⟩,
  ⟨3507337,3798286⟩,
  ⟨3507301,3798254⟩,
  ⟨3507265,3798221⟩,
  ⟨3507228,3798189⟩,
  ⟨3507192,3798157⟩,
  ⟨3507156,3798125⟩,
  ⟨3507119,3798093⟩,
  ⟨3507083,3798060⟩,
  ⟨3507047,3798028⟩,
  ⟨3507010,3797996⟩,
  ⟨3506974,3797964⟩,
  ⟨3506938,3797932⟩,
  ⟨3506901,3797899⟩,
  ⟨3506865,3797867⟩,
  ⟨3506829,3797835⟩,
  ⟨3506792,3797803⟩,
  ⟨3506756,3797771⟩,
  ⟨3506720,3797738⟩,
  ⟨3506683,3797706⟩,
  ⟨3506647,3797674⟩,
  ⟨3506611,3797642⟩,
  ⟨3506574,3797610⟩,
  ⟨3506538,3797578⟩,
  ⟨3506502,3797545⟩,
  ⟨3506466,3797513⟩,
  ⟨3506429,3797481⟩,
  ⟨3506393,3797449⟩,
  ⟨3506357,3797417⟩,
  ⟨3506320,3797385⟩,
  ⟨3506284,3797352⟩,
  ⟨3506248,3797320⟩
]

theorem screenB536700Block15392_15424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15392 screenB536700Boundary15424 screenB536700Rows15392_15424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15392 screenB536700Rows15392_15424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15424_15456 : List CellEndpoint := [
  ⟨3506212,3797288⟩,
  ⟨3506175,3797256⟩,
  ⟨3506139,3797224⟩,
  ⟨3506103,3797192⟩,
  ⟨3506066,3797159⟩,
  ⟨3506030,3797127⟩,
  ⟨3505994,3797095⟩,
  ⟨3505958,3797063⟩,
  ⟨3505921,3797031⟩,
  ⟨3505885,3796999⟩,
  ⟨3505849,3796967⟩,
  ⟨3505812,3796935⟩,
  ⟨3505776,3796902⟩,
  ⟨3505740,3796870⟩,
  ⟨3505704,3796838⟩,
  ⟨3505667,3796806⟩,
  ⟨3505631,3796774⟩,
  ⟨3505595,3796742⟩,
  ⟨3505559,3796710⟩,
  ⟨3505522,3796678⟩,
  ⟨3505486,3796645⟩,
  ⟨3505450,3796613⟩,
  ⟨3505414,3796581⟩,
  ⟨3505377,3796549⟩,
  ⟨3505341,3796517⟩,
  ⟨3505305,3796485⟩,
  ⟨3505269,3796453⟩,
  ⟨3505232,3796421⟩,
  ⟨3505196,3796389⟩,
  ⟨3505160,3796356⟩,
  ⟨3505124,3796324⟩,
  ⟨3505087,3796292⟩
]

theorem screenB536700Block15424_15456 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15424 screenB536700Boundary15456 screenB536700Rows15424_15456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15424 screenB536700Rows15424_15456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15456_15488 : List CellEndpoint := [
  ⟨3505051,3796260⟩,
  ⟨3505015,3796228⟩,
  ⟨3504979,3796196⟩,
  ⟨3504942,3796164⟩,
  ⟨3504906,3796132⟩,
  ⟨3504870,3796100⟩,
  ⟨3504834,3796068⟩,
  ⟨3504798,3796035⟩,
  ⟨3504761,3796003⟩,
  ⟨3504725,3795971⟩,
  ⟨3504689,3795939⟩,
  ⟨3504653,3795907⟩,
  ⟨3504617,3795875⟩,
  ⟨3504580,3795843⟩,
  ⟨3504544,3795811⟩,
  ⟨3504508,3795779⟩,
  ⟨3504472,3795747⟩,
  ⟨3504436,3795715⟩,
  ⟨3504399,3795683⟩,
  ⟨3504363,3795651⟩,
  ⟨3504327,3795619⟩,
  ⟨3504291,3795587⟩,
  ⟨3504255,3795554⟩,
  ⟨3504218,3795522⟩,
  ⟨3504182,3795490⟩,
  ⟨3504146,3795458⟩,
  ⟨3504110,3795426⟩,
  ⟨3504074,3795394⟩,
  ⟨3504037,3795362⟩,
  ⟨3504001,3795330⟩,
  ⟨3503965,3795298⟩,
  ⟨3503929,3795266⟩
]

theorem screenB536700Block15456_15488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15456 screenB536700Boundary15488 screenB536700Rows15456_15488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15456 screenB536700Rows15456_15488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15488_15520 : List CellEndpoint := [
  ⟨3503893,3795234⟩,
  ⟨3503857,3795202⟩,
  ⟨3503820,3795170⟩,
  ⟨3503784,3795138⟩,
  ⟨3503748,3795106⟩,
  ⟨3503712,3795074⟩,
  ⟨3503676,3795042⟩,
  ⟨3503640,3795010⟩,
  ⟨3503603,3794978⟩,
  ⟨3503567,3794946⟩,
  ⟨3503531,3794914⟩,
  ⟨3503495,3794882⟩,
  ⟨3503459,3794850⟩,
  ⟨3503423,3794818⟩,
  ⟨3503387,3794786⟩,
  ⟨3503350,3794754⟩,
  ⟨3503314,3794722⟩,
  ⟨3503278,3794690⟩,
  ⟨3503242,3794658⟩,
  ⟨3503206,3794626⟩,
  ⟨3503170,3794594⟩,
  ⟨3503134,3794562⟩,
  ⟨3503097,3794530⟩,
  ⟨3503061,3794498⟩,
  ⟨3503025,3794466⟩,
  ⟨3502989,3794434⟩,
  ⟨3502953,3794402⟩,
  ⟨3502917,3794370⟩,
  ⟨3502881,3794338⟩,
  ⟨3502845,3794306⟩,
  ⟨3502808,3794274⟩,
  ⟨3502772,3794242⟩
]

theorem screenB536700Block15488_15520 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15488 screenB536700Boundary15520 screenB536700Rows15488_15520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15488 screenB536700Rows15488_15520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15520_15552 : List CellEndpoint := [
  ⟨3502736,3794210⟩,
  ⟨3502700,3794178⟩,
  ⟨3502664,3794146⟩,
  ⟨3502628,3794114⟩,
  ⟨3502592,3794082⟩,
  ⟨3502556,3794050⟩,
  ⟨3502520,3794018⟩,
  ⟨3502483,3793986⟩,
  ⟨3502447,3793954⟩,
  ⟨3502411,3793922⟩,
  ⟨3502375,3793890⟩,
  ⟨3502339,3793858⟩,
  ⟨3502303,3793826⟩,
  ⟨3502267,3793794⟩,
  ⟨3502231,3793762⟩,
  ⟨3502195,3793730⟩,
  ⟨3502159,3793698⟩,
  ⟨3502123,3793666⟩,
  ⟨3502086,3793634⟩,
  ⟨3502050,3793603⟩,
  ⟨3502014,3793571⟩,
  ⟨3501978,3793539⟩,
  ⟨3501942,3793507⟩,
  ⟨3501906,3793475⟩,
  ⟨3501870,3793443⟩,
  ⟨3501834,3793411⟩,
  ⟨3501798,3793379⟩,
  ⟨3501762,3793347⟩,
  ⟨3501726,3793315⟩,
  ⟨3501690,3793283⟩,
  ⟨3501654,3793251⟩,
  ⟨3501618,3793219⟩
]

theorem screenB536700Block15520_15552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15520 screenB536700Boundary15552 screenB536700Rows15520_15552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15520 screenB536700Rows15520_15552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15552_15584 : List CellEndpoint := [
  ⟨3501581,3793187⟩,
  ⟨3501545,3793155⟩,
  ⟨3501509,3793124⟩,
  ⟨3501473,3793092⟩,
  ⟨3501437,3793060⟩,
  ⟨3501401,3793028⟩,
  ⟨3501365,3792996⟩,
  ⟨3501329,3792964⟩,
  ⟨3501293,3792932⟩,
  ⟨3501257,3792900⟩,
  ⟨3501221,3792868⟩,
  ⟨3501185,3792836⟩,
  ⟨3501149,3792804⟩,
  ⟨3501113,3792773⟩,
  ⟨3501077,3792741⟩,
  ⟨3501041,3792709⟩,
  ⟨3501005,3792677⟩,
  ⟨3500969,3792645⟩,
  ⟨3500933,3792613⟩,
  ⟨3500897,3792581⟩,
  ⟨3500861,3792549⟩,
  ⟨3500825,3792517⟩,
  ⟨3500789,3792486⟩,
  ⟨3500753,3792454⟩,
  ⟨3500717,3792422⟩,
  ⟨3500681,3792390⟩,
  ⟨3500645,3792358⟩,
  ⟨3500609,3792326⟩,
  ⟨3500573,3792294⟩,
  ⟨3500537,3792262⟩,
  ⟨3500501,3792231⟩,
  ⟨3500465,3792199⟩
]

theorem screenB536700Block15552_15584 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15552 screenB536700Boundary15584 screenB536700Rows15552_15584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15552 screenB536700Rows15552_15584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15584_15616 : List CellEndpoint := [
  ⟨3500429,3792167⟩,
  ⟨3500393,3792135⟩,
  ⟨3500357,3792103⟩,
  ⟨3500321,3792071⟩,
  ⟨3500285,3792039⟩,
  ⟨3500249,3792008⟩,
  ⟨3500213,3791976⟩,
  ⟨3500177,3791944⟩,
  ⟨3500141,3791912⟩,
  ⟨3500105,3791880⟩,
  ⟨3500069,3791848⟩,
  ⟨3500033,3791817⟩,
  ⟨3499997,3791785⟩,
  ⟨3499961,3791753⟩,
  ⟨3499925,3791721⟩,
  ⟨3499889,3791689⟩,
  ⟨3499853,3791657⟩,
  ⟨3499817,3791625⟩,
  ⟨3499781,3791594⟩,
  ⟨3499745,3791562⟩,
  ⟨3499709,3791530⟩,
  ⟨3499673,3791498⟩,
  ⟨3499637,3791466⟩,
  ⟨3499601,3791435⟩,
  ⟨3499565,3791403⟩,
  ⟨3499529,3791371⟩,
  ⟨3499493,3791339⟩,
  ⟨3499457,3791307⟩,
  ⟨3499421,3791275⟩,
  ⟨3499385,3791244⟩,
  ⟨3499349,3791212⟩,
  ⟨3499313,3791180⟩
]

theorem screenB536700Block15584_15616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15584 screenB536700Boundary15616 screenB536700Rows15584_15616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15584 screenB536700Rows15584_15616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15616_15648 : List CellEndpoint := [
  ⟨3499277,3791148⟩,
  ⟨3499241,3791116⟩,
  ⟨3499206,3791085⟩,
  ⟨3499170,3791053⟩,
  ⟨3499134,3791021⟩,
  ⟨3499098,3790989⟩,
  ⟨3499062,3790957⟩,
  ⟨3499026,3790926⟩,
  ⟨3498990,3790894⟩,
  ⟨3498954,3790862⟩,
  ⟨3498918,3790830⟩,
  ⟨3498882,3790798⟩,
  ⟨3498846,3790767⟩,
  ⟨3498810,3790735⟩,
  ⟨3498774,3790703⟩,
  ⟨3498738,3790671⟩,
  ⟨3498703,3790640⟩,
  ⟨3498667,3790608⟩,
  ⟨3498631,3790576⟩,
  ⟨3498595,3790544⟩,
  ⟨3498559,3790512⟩,
  ⟨3498523,3790481⟩,
  ⟨3498487,3790449⟩,
  ⟨3498451,3790417⟩,
  ⟨3498415,3790385⟩,
  ⟨3498379,3790354⟩,
  ⟨3498343,3790322⟩,
  ⟨3498308,3790290⟩,
  ⟨3498272,3790258⟩,
  ⟨3498236,3790227⟩,
  ⟨3498200,3790195⟩,
  ⟨3498164,3790163⟩
]

theorem screenB536700Block15616_15648 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15616 screenB536700Boundary15648 screenB536700Rows15616_15648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15616 screenB536700Rows15616_15648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15648_15680 : List CellEndpoint := [
  ⟨3498128,3790131⟩,
  ⟨3498092,3790100⟩,
  ⟨3498056,3790068⟩,
  ⟨3498020,3790036⟩,
  ⟨3497985,3790004⟩,
  ⟨3497949,3789973⟩,
  ⟨3497913,3789941⟩,
  ⟨3497877,3789909⟩,
  ⟨3497841,3789877⟩,
  ⟨3497805,3789846⟩,
  ⟨3497769,3789814⟩,
  ⟨3497733,3789782⟩,
  ⟨3497698,3789751⟩,
  ⟨3497662,3789719⟩,
  ⟨3497626,3789687⟩,
  ⟨3497590,3789655⟩,
  ⟨3497554,3789624⟩,
  ⟨3497518,3789592⟩,
  ⟨3497482,3789560⟩,
  ⟨3497447,3789529⟩,
  ⟨3497411,3789497⟩,
  ⟨3497375,3789465⟩,
  ⟨3497339,3789433⟩,
  ⟨3497303,3789402⟩,
  ⟨3497267,3789370⟩,
  ⟨3497232,3789338⟩,
  ⟨3497196,3789307⟩,
  ⟨3497160,3789275⟩,
  ⟨3497124,3789243⟩,
  ⟨3497088,3789211⟩,
  ⟨3497052,3789180⟩,
  ⟨3497017,3789148⟩
]

theorem screenB536700Block15648_15680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15648 screenB536700Boundary15680 screenB536700Rows15648_15680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15648 screenB536700Rows15648_15680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15680_15712 : List CellEndpoint := [
  ⟨3496981,3789116⟩,
  ⟨3496945,3789085⟩,
  ⟨3496909,3789053⟩,
  ⟨3496873,3789021⟩,
  ⟨3496837,3788990⟩,
  ⟨3496802,3788958⟩,
  ⟨3496766,3788926⟩,
  ⟨3496730,3788895⟩,
  ⟨3496694,3788863⟩,
  ⟨3496658,3788831⟩,
  ⟨3496623,3788800⟩,
  ⟨3496587,3788768⟩,
  ⟨3496551,3788736⟩,
  ⟨3496515,3788705⟩,
  ⟨3496479,3788673⟩,
  ⟨3496444,3788641⟩,
  ⟨3496408,3788610⟩,
  ⟨3496372,3788578⟩,
  ⟨3496336,3788546⟩,
  ⟨3496300,3788515⟩,
  ⟨3496265,3788483⟩,
  ⟨3496229,3788451⟩,
  ⟨3496193,3788420⟩,
  ⟨3496157,3788388⟩,
  ⟨3496121,3788356⟩,
  ⟨3496086,3788325⟩,
  ⟨3496050,3788293⟩,
  ⟨3496014,3788261⟩,
  ⟨3495978,3788230⟩,
  ⟨3495942,3788198⟩,
  ⟨3495907,3788167⟩,
  ⟨3495871,3788135⟩
]

theorem screenB536700Block15680_15712 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15680 screenB536700Boundary15712 screenB536700Rows15680_15712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15680 screenB536700Rows15680_15712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15712_15744 : List CellEndpoint := [
  ⟨3495835,3788103⟩,
  ⟨3495799,3788072⟩,
  ⟨3495764,3788040⟩,
  ⟨3495728,3788008⟩,
  ⟨3495692,3787977⟩,
  ⟨3495656,3787945⟩,
  ⟨3495621,3787913⟩,
  ⟨3495585,3787882⟩,
  ⟨3495549,3787850⟩,
  ⟨3495513,3787819⟩,
  ⟨3495478,3787787⟩,
  ⟨3495442,3787755⟩,
  ⟨3495406,3787724⟩,
  ⟨3495370,3787692⟩,
  ⟨3495335,3787661⟩,
  ⟨3495299,3787629⟩,
  ⟨3495263,3787597⟩,
  ⟨3495227,3787566⟩,
  ⟨3495192,3787534⟩,
  ⟨3495156,3787503⟩,
  ⟨3495120,3787471⟩,
  ⟨3495084,3787439⟩,
  ⟨3495049,3787408⟩,
  ⟨3495013,3787376⟩,
  ⟨3494977,3787345⟩,
  ⟨3494941,3787313⟩,
  ⟨3494906,3787281⟩,
  ⟨3494870,3787250⟩,
  ⟨3494834,3787218⟩,
  ⟨3494798,3787187⟩,
  ⟨3494763,3787155⟩,
  ⟨3494727,3787123⟩
]

theorem screenB536700Block15712_15744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15712 screenB536700Boundary15744 screenB536700Rows15712_15744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15712 screenB536700Rows15712_15744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15744_15776 : List CellEndpoint := [
  ⟨3494691,3787092⟩,
  ⟨3494656,3787060⟩,
  ⟨3494620,3787029⟩,
  ⟨3494584,3786997⟩,
  ⟨3494548,3786966⟩,
  ⟨3494513,3786934⟩,
  ⟨3494477,3786902⟩,
  ⟨3494441,3786871⟩,
  ⟨3494406,3786839⟩,
  ⟨3494370,3786808⟩,
  ⟨3494334,3786776⟩,
  ⟨3494298,3786745⟩,
  ⟨3494263,3786713⟩,
  ⟨3494227,3786682⟩,
  ⟨3494191,3786650⟩,
  ⟨3494156,3786618⟩,
  ⟨3494120,3786587⟩,
  ⟨3494084,3786555⟩,
  ⟨3494049,3786524⟩,
  ⟨3494013,3786492⟩,
  ⟨3493977,3786461⟩,
  ⟨3493942,3786429⟩,
  ⟨3493906,3786398⟩,
  ⟨3493870,3786366⟩,
  ⟨3493835,3786335⟩,
  ⟨3493799,3786303⟩,
  ⟨3493763,3786272⟩,
  ⟨3493727,3786240⟩,
  ⟨3493692,3786208⟩,
  ⟨3493656,3786177⟩,
  ⟨3493620,3786145⟩,
  ⟨3493585,3786114⟩
]

theorem screenB536700Block15744_15776 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15744 screenB536700Boundary15776 screenB536700Rows15744_15776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15744 screenB536700Rows15744_15776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15776_15808 : List CellEndpoint := [
  ⟨3493549,3786082⟩,
  ⟨3493513,3786051⟩,
  ⟨3493478,3786019⟩,
  ⟨3493442,3785988⟩,
  ⟨3493406,3785956⟩,
  ⟨3493371,3785925⟩,
  ⟨3493335,3785893⟩,
  ⟨3493300,3785862⟩,
  ⟨3493264,3785830⟩,
  ⟨3493228,3785799⟩,
  ⟨3493193,3785767⟩,
  ⟨3493157,3785736⟩,
  ⟨3493121,3785704⟩,
  ⟨3493086,3785673⟩,
  ⟨3493050,3785641⟩,
  ⟨3493014,3785610⟩,
  ⟨3492979,3785578⟩,
  ⟨3492943,3785547⟩,
  ⟨3492907,3785515⟩,
  ⟨3492872,3785484⟩,
  ⟨3492836,3785452⟩,
  ⟨3492801,3785421⟩,
  ⟨3492765,3785389⟩,
  ⟨3492729,3785358⟩,
  ⟨3492694,3785326⟩,
  ⟨3492658,3785295⟩,
  ⟨3492622,3785263⟩,
  ⟨3492587,3785232⟩,
  ⟨3492551,3785201⟩,
  ⟨3492516,3785169⟩,
  ⟨3492480,3785138⟩,
  ⟨3492444,3785106⟩
]

theorem screenB536700Block15776_15808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15776 screenB536700Boundary15808 screenB536700Rows15776_15808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15776 screenB536700Rows15776_15808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15808_15840 : List CellEndpoint := [
  ⟨3492409,3785075⟩,
  ⟨3492373,3785043⟩,
  ⟨3492338,3785012⟩,
  ⟨3492302,3784980⟩,
  ⟨3492266,3784949⟩,
  ⟨3492231,3784917⟩,
  ⟨3492195,3784886⟩,
  ⟨3492160,3784854⟩,
  ⟨3492124,3784823⟩,
  ⟨3492088,3784792⟩,
  ⟨3492053,3784760⟩,
  ⟨3492017,3784729⟩,
  ⟨3491982,3784697⟩,
  ⟨3491946,3784666⟩,
  ⟨3491910,3784634⟩,
  ⟨3491875,3784603⟩,
  ⟨3491839,3784571⟩,
  ⟨3491804,3784540⟩,
  ⟨3491768,3784509⟩,
  ⟨3491733,3784477⟩,
  ⟨3491697,3784446⟩,
  ⟨3491661,3784414⟩,
  ⟨3491626,3784383⟩,
  ⟨3491590,3784351⟩,
  ⟨3491555,3784320⟩,
  ⟨3491519,3784289⟩,
  ⟨3491484,3784257⟩,
  ⟨3491448,3784226⟩,
  ⟨3491413,3784194⟩,
  ⟨3491377,3784163⟩,
  ⟨3491341,3784132⟩,
  ⟨3491306,3784100⟩
]

theorem screenB536700Block15808_15840 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15808 screenB536700Boundary15840 screenB536700Rows15808_15840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15808 screenB536700Rows15808_15840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15840_15872 : List CellEndpoint := [
  ⟨3491270,3784069⟩,
  ⟨3491235,3784037⟩,
  ⟨3491199,3784006⟩,
  ⟨3491164,3783975⟩,
  ⟨3491128,3783943⟩,
  ⟨3491093,3783912⟩,
  ⟨3491057,3783880⟩,
  ⟨3491021,3783849⟩,
  ⟨3490986,3783818⟩,
  ⟨3490950,3783786⟩,
  ⟨3490915,3783755⟩,
  ⟨3490879,3783723⟩,
  ⟨3490844,3783692⟩,
  ⟨3490808,3783661⟩,
  ⟨3490773,3783629⟩,
  ⟨3490737,3783598⟩,
  ⟨3490702,3783566⟩,
  ⟨3490666,3783535⟩,
  ⟨3490631,3783504⟩,
  ⟨3490595,3783472⟩,
  ⟨3490560,3783441⟩,
  ⟨3490524,3783410⟩,
  ⟨3490489,3783378⟩,
  ⟨3490453,3783347⟩,
  ⟨3490418,3783315⟩,
  ⟨3490382,3783284⟩,
  ⟨3490347,3783253⟩,
  ⟨3490311,3783221⟩,
  ⟨3490276,3783190⟩,
  ⟨3490240,3783159⟩,
  ⟨3490205,3783127⟩,
  ⟨3490169,3783096⟩
]

theorem screenB536700Block15840_15872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15840 screenB536700Boundary15872 screenB536700Rows15840_15872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15840 screenB536700Rows15840_15872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15872_15904 : List CellEndpoint := [
  ⟨3490134,3783065⟩,
  ⟨3490098,3783033⟩,
  ⟨3490063,3783002⟩,
  ⟨3490027,3782971⟩,
  ⟨3489992,3782939⟩,
  ⟨3489956,3782908⟩,
  ⟨3489921,3782877⟩,
  ⟨3489885,3782845⟩,
  ⟨3489850,3782814⟩,
  ⟨3489814,3782782⟩,
  ⟨3489779,3782751⟩,
  ⟨3489743,3782720⟩,
  ⟨3489708,3782688⟩,
  ⟨3489672,3782657⟩,
  ⟨3489637,3782626⟩,
  ⟨3489601,3782595⟩,
  ⟨3489566,3782563⟩,
  ⟨3489530,3782532⟩,
  ⟨3489495,3782501⟩,
  ⟨3489460,3782469⟩,
  ⟨3489424,3782438⟩,
  ⟨3489389,3782407⟩,
  ⟨3489353,3782375⟩,
  ⟨3489318,3782344⟩,
  ⟨3489282,3782313⟩,
  ⟨3489247,3782281⟩,
  ⟨3489211,3782250⟩,
  ⟨3489176,3782219⟩,
  ⟨3489140,3782187⟩,
  ⟨3489105,3782156⟩,
  ⟨3489070,3782125⟩,
  ⟨3489034,3782094⟩
]

theorem screenB536700Block15872_15904 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15872 screenB536700Boundary15904 screenB536700Rows15872_15904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15872 screenB536700Rows15872_15904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15904_15936 : List CellEndpoint := [
  ⟨3488999,3782062⟩,
  ⟨3488963,3782031⟩,
  ⟨3488928,3782000⟩,
  ⟨3488892,3781968⟩,
  ⟨3488857,3781937⟩,
  ⟨3488821,3781906⟩,
  ⟨3488786,3781874⟩,
  ⟨3488751,3781843⟩,
  ⟨3488715,3781812⟩,
  ⟨3488680,3781781⟩,
  ⟨3488644,3781749⟩,
  ⟨3488609,3781718⟩,
  ⟨3488574,3781687⟩,
  ⟨3488538,3781656⟩,
  ⟨3488503,3781624⟩,
  ⟨3488467,3781593⟩,
  ⟨3488432,3781562⟩,
  ⟨3488396,3781530⟩,
  ⟨3488361,3781499⟩,
  ⟨3488326,3781468⟩,
  ⟨3488290,3781437⟩,
  ⟨3488255,3781405⟩,
  ⟨3488219,3781374⟩,
  ⟨3488184,3781343⟩,
  ⟨3488149,3781312⟩,
  ⟨3488113,3781280⟩,
  ⟨3488078,3781249⟩,
  ⟨3488042,3781218⟩,
  ⟨3488007,3781187⟩,
  ⟨3487972,3781155⟩,
  ⟨3487936,3781124⟩,
  ⟨3487901,3781093⟩
]

theorem screenB536700Block15904_15936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15904 screenB536700Boundary15936 screenB536700Rows15904_15936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15904 screenB536700Rows15904_15936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15936_15968 : List CellEndpoint := [
  ⟨3487865,3781062⟩,
  ⟨3487830,3781030⟩,
  ⟨3487795,3780999⟩,
  ⟨3487759,3780968⟩,
  ⟨3487724,3780937⟩,
  ⟨3487689,3780905⟩,
  ⟨3487653,3780874⟩,
  ⟨3487618,3780843⟩,
  ⟨3487582,3780812⟩,
  ⟨3487547,3780781⟩,
  ⟨3487512,3780749⟩,
  ⟨3487476,3780718⟩,
  ⟨3487441,3780687⟩,
  ⟨3487406,3780656⟩,
  ⟨3487370,3780624⟩,
  ⟨3487335,3780593⟩,
  ⟨3487299,3780562⟩,
  ⟨3487264,3780531⟩,
  ⟨3487229,3780500⟩,
  ⟨3487193,3780468⟩,
  ⟨3487158,3780437⟩,
  ⟨3487123,3780406⟩,
  ⟨3487087,3780375⟩,
  ⟨3487052,3780344⟩,
  ⟨3487017,3780312⟩,
  ⟨3486981,3780281⟩,
  ⟨3486946,3780250⟩,
  ⟨3486911,3780219⟩,
  ⟨3486875,3780188⟩,
  ⟨3486840,3780156⟩,
  ⟨3486805,3780125⟩,
  ⟨3486769,3780094⟩
]

theorem screenB536700Block15936_15968 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15936 screenB536700Boundary15968 screenB536700Rows15936_15968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15936 screenB536700Rows15936_15968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15968_16000 : List CellEndpoint := [
  ⟨3486734,3780063⟩,
  ⟨3486699,3780032⟩,
  ⟨3486663,3780000⟩,
  ⟨3486628,3779969⟩,
  ⟨3486593,3779938⟩,
  ⟨3486557,3779907⟩,
  ⟨3486522,3779876⟩,
  ⟨3486487,3779845⟩,
  ⟨3486451,3779813⟩,
  ⟨3486416,3779782⟩,
  ⟨3486381,3779751⟩,
  ⟨3486345,3779720⟩,
  ⟨3486310,3779689⟩,
  ⟨3486275,3779658⟩,
  ⟨3486239,3779626⟩,
  ⟨3486204,3779595⟩,
  ⟨3486169,3779564⟩,
  ⟨3486133,3779533⟩,
  ⟨3486098,3779502⟩,
  ⟨3486063,3779471⟩,
  ⟨3486028,3779440⟩,
  ⟨3485992,3779408⟩,
  ⟨3485957,3779377⟩,
  ⟨3485922,3779346⟩,
  ⟨3485886,3779315⟩,
  ⟨3485851,3779284⟩,
  ⟨3485816,3779253⟩,
  ⟨3485780,3779221⟩,
  ⟨3485745,3779190⟩,
  ⟨3485710,3779159⟩,
  ⟨3485675,3779128⟩,
  ⟨3485639,3779097⟩
]

theorem screenB536700Block15968_16000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15968 screenB536700Boundary16000 screenB536700Rows15968_16000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 15968 screenB536700Rows15968_16000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16000_16032 : List CellEndpoint := [
  ⟨3485604,3779066⟩,
  ⟨3485569,3779035⟩,
  ⟨3485534,3779004⟩,
  ⟨3485498,3778972⟩,
  ⟨3485463,3778941⟩,
  ⟨3485428,3778910⟩,
  ⟨3485392,3778879⟩,
  ⟨3485357,3778848⟩,
  ⟨3485322,3778817⟩,
  ⟨3485287,3778786⟩,
  ⟨3485251,3778755⟩,
  ⟨3485216,3778724⟩,
  ⟨3485181,3778692⟩,
  ⟨3485146,3778661⟩,
  ⟨3485110,3778630⟩,
  ⟨3485075,3778599⟩,
  ⟨3485040,3778568⟩,
  ⟨3485005,3778537⟩,
  ⟨3484969,3778506⟩,
  ⟨3484934,3778475⟩,
  ⟨3484899,3778444⟩,
  ⟨3484864,3778412⟩,
  ⟨3484828,3778381⟩,
  ⟨3484793,3778350⟩,
  ⟨3484758,3778319⟩,
  ⟨3484723,3778288⟩,
  ⟨3484687,3778257⟩,
  ⟨3484652,3778226⟩,
  ⟨3484617,3778195⟩,
  ⟨3484582,3778164⟩,
  ⟨3484547,3778133⟩,
  ⟨3484511,3778102⟩
]

theorem screenB536700Block16000_16032 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16000 screenB536700Boundary16032 screenB536700Rows16000_16032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16000 screenB536700Rows16000_16032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16032_16064 : List CellEndpoint := [
  ⟨3484476,3778071⟩,
  ⟨3484441,3778039⟩,
  ⟨3484406,3778008⟩,
  ⟨3484370,3777977⟩,
  ⟨3484335,3777946⟩,
  ⟨3484300,3777915⟩,
  ⟨3484265,3777884⟩,
  ⟨3484230,3777853⟩,
  ⟨3484194,3777822⟩,
  ⟨3484159,3777791⟩,
  ⟨3484124,3777760⟩,
  ⟨3484089,3777729⟩,
  ⟨3484054,3777698⟩,
  ⟨3484018,3777667⟩,
  ⟨3483983,3777636⟩,
  ⟨3483948,3777605⟩,
  ⟨3483913,3777574⟩,
  ⟨3483878,3777543⟩,
  ⟨3483842,3777511⟩,
  ⟨3483807,3777480⟩,
  ⟨3483772,3777449⟩,
  ⟨3483737,3777418⟩,
  ⟨3483702,3777387⟩,
  ⟨3483666,3777356⟩,
  ⟨3483631,3777325⟩,
  ⟨3483596,3777294⟩,
  ⟨3483561,3777263⟩,
  ⟨3483526,3777232⟩,
  ⟨3483491,3777201⟩,
  ⟨3483455,3777170⟩,
  ⟨3483420,3777139⟩,
  ⟨3483385,3777108⟩
]

theorem screenB536700Block16032_16064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16032 screenB536700Boundary16064 screenB536700Rows16032_16064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16032 screenB536700Rows16032_16064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16064_16096 : List CellEndpoint := [
  ⟨3483350,3777077⟩,
  ⟨3483315,3777046⟩,
  ⟨3483280,3777015⟩,
  ⟨3483244,3776984⟩,
  ⟨3483209,3776953⟩,
  ⟨3483174,3776922⟩,
  ⟨3483139,3776891⟩,
  ⟨3483104,3776860⟩,
  ⟨3483069,3776829⟩,
  ⟨3483033,3776798⟩,
  ⟨3482998,3776767⟩,
  ⟨3482963,3776736⟩,
  ⟨3482928,3776705⟩,
  ⟨3482893,3776674⟩,
  ⟨3482858,3776643⟩,
  ⟨3482822,3776612⟩,
  ⟨3482787,3776581⟩,
  ⟨3482752,3776550⟩,
  ⟨3482717,3776519⟩,
  ⟨3482682,3776488⟩,
  ⟨3482647,3776457⟩,
  ⟨3482612,3776426⟩,
  ⟨3482577,3776395⟩,
  ⟨3482541,3776364⟩,
  ⟨3482506,3776333⟩,
  ⟨3482471,3776302⟩,
  ⟨3482436,3776271⟩,
  ⟨3482401,3776240⟩,
  ⟨3482366,3776209⟩,
  ⟨3482331,3776178⟩,
  ⟨3482296,3776147⟩,
  ⟨3482260,3776116⟩
]

theorem screenB536700Block16064_16096 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16064 screenB536700Boundary16096 screenB536700Rows16064_16096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16064 screenB536700Rows16064_16096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16096_16128 : List CellEndpoint := [
  ⟨3482225,3776085⟩,
  ⟨3482190,3776054⟩,
  ⟨3482155,3776023⟩,
  ⟨3482120,3775992⟩,
  ⟨3482085,3775961⟩,
  ⟨3482050,3775930⟩,
  ⟨3482015,3775899⟩,
  ⟨3481980,3775869⟩,
  ⟨3481944,3775838⟩,
  ⟨3481909,3775807⟩,
  ⟨3481874,3775776⟩,
  ⟨3481839,3775745⟩,
  ⟨3481804,3775714⟩,
  ⟨3481769,3775683⟩,
  ⟨3481734,3775652⟩,
  ⟨3481699,3775621⟩,
  ⟨3481664,3775590⟩,
  ⟨3481629,3775559⟩,
  ⟨3481593,3775528⟩,
  ⟨3481558,3775497⟩,
  ⟨3481523,3775466⟩,
  ⟨3481488,3775435⟩,
  ⟨3481453,3775404⟩,
  ⟨3481418,3775373⟩,
  ⟨3481383,3775343⟩,
  ⟨3481348,3775312⟩,
  ⟨3481313,3775281⟩,
  ⟨3481278,3775250⟩,
  ⟨3481243,3775219⟩,
  ⟨3481208,3775188⟩,
  ⟨3481173,3775157⟩,
  ⟨3481137,3775126⟩
]

theorem screenB536700Block16096_16128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16096 screenB536700Boundary16128 screenB536700Rows16096_16128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16096 screenB536700Rows16096_16128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16128_16160 : List CellEndpoint := [
  ⟨3481102,3775095⟩,
  ⟨3481067,3775064⟩,
  ⟨3481032,3775033⟩,
  ⟨3480997,3775002⟩,
  ⟨3480962,3774972⟩,
  ⟨3480927,3774941⟩,
  ⟨3480892,3774910⟩,
  ⟨3480857,3774879⟩,
  ⟨3480822,3774848⟩,
  ⟨3480787,3774817⟩,
  ⟨3480752,3774786⟩,
  ⟨3480717,3774755⟩,
  ⟨3480682,3774724⟩,
  ⟨3480647,3774693⟩,
  ⟨3480612,3774663⟩,
  ⟨3480577,3774632⟩,
  ⟨3480542,3774601⟩,
  ⟨3480507,3774570⟩,
  ⟨3480472,3774539⟩,
  ⟨3480437,3774508⟩,
  ⟨3480402,3774477⟩,
  ⟨3480367,3774446⟩,
  ⟨3480331,3774416⟩,
  ⟨3480296,3774385⟩,
  ⟨3480261,3774354⟩,
  ⟨3480226,3774323⟩,
  ⟨3480191,3774292⟩,
  ⟨3480156,3774261⟩,
  ⟨3480121,3774230⟩,
  ⟨3480086,3774199⟩,
  ⟨3480051,3774169⟩,
  ⟨3480016,3774138⟩
]

theorem screenB536700Block16128_16160 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16128 screenB536700Boundary16160 screenB536700Rows16128_16160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16128 screenB536700Rows16128_16160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16160_16192 : List CellEndpoint := [
  ⟨3479981,3774107⟩,
  ⟨3479946,3774076⟩,
  ⟨3479911,3774045⟩,
  ⟨3479876,3774014⟩,
  ⟨3479841,3773983⟩,
  ⟨3479806,3773953⟩,
  ⟨3479771,3773922⟩,
  ⟨3479736,3773891⟩,
  ⟨3479701,3773860⟩,
  ⟨3479666,3773829⟩,
  ⟨3479631,3773798⟩,
  ⟨3479596,3773768⟩,
  ⟨3479561,3773737⟩,
  ⟨3479526,3773706⟩,
  ⟨3479491,3773675⟩,
  ⟨3479456,3773644⟩,
  ⟨3479421,3773613⟩,
  ⟨3479386,3773583⟩,
  ⟨3479351,3773552⟩,
  ⟨3479316,3773521⟩,
  ⟨3479281,3773490⟩,
  ⟨3479246,3773459⟩,
  ⟨3479211,3773428⟩,
  ⟨3479177,3773398⟩,
  ⟨3479142,3773367⟩,
  ⟨3479107,3773336⟩,
  ⟨3479072,3773305⟩,
  ⟨3479037,3773274⟩,
  ⟨3479002,3773244⟩,
  ⟨3478967,3773213⟩,
  ⟨3478932,3773182⟩,
  ⟨3478897,3773151⟩
]

theorem screenB536700Block16160_16192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16160 screenB536700Boundary16192 screenB536700Rows16160_16192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16160 screenB536700Rows16160_16192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16192_16224 : List CellEndpoint := [
  ⟨3478862,3773120⟩,
  ⟨3478827,3773089⟩,
  ⟨3478792,3773059⟩,
  ⟨3478757,3773028⟩,
  ⟨3478722,3772997⟩,
  ⟨3478687,3772966⟩,
  ⟨3478652,3772935⟩,
  ⟨3478617,3772905⟩,
  ⟨3478582,3772874⟩,
  ⟨3478547,3772843⟩,
  ⟨3478512,3772812⟩,
  ⟨3478477,3772782⟩,
  ⟨3478443,3772751⟩,
  ⟨3478408,3772720⟩,
  ⟨3478373,3772689⟩,
  ⟨3478338,3772658⟩,
  ⟨3478303,3772628⟩,
  ⟨3478268,3772597⟩,
  ⟨3478233,3772566⟩,
  ⟨3478198,3772535⟩,
  ⟨3478163,3772505⟩,
  ⟨3478128,3772474⟩,
  ⟨3478093,3772443⟩,
  ⟨3478058,3772412⟩,
  ⟨3478023,3772381⟩,
  ⟨3477988,3772351⟩,
  ⟨3477954,3772320⟩,
  ⟨3477919,3772289⟩,
  ⟨3477884,3772258⟩,
  ⟨3477849,3772228⟩,
  ⟨3477814,3772197⟩,
  ⟨3477779,3772166⟩
]

theorem screenB536700Block16192_16224 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16192 screenB536700Boundary16224 screenB536700Rows16192_16224 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16192 screenB536700Rows16192_16224 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16224_16256 : List CellEndpoint := [
  ⟨3477744,3772135⟩,
  ⟨3477709,3772105⟩,
  ⟨3477674,3772074⟩,
  ⟨3477639,3772043⟩,
  ⟨3477605,3772012⟩,
  ⟨3477570,3771982⟩,
  ⟨3477535,3771951⟩,
  ⟨3477500,3771920⟩,
  ⟨3477465,3771889⟩,
  ⟨3477430,3771859⟩,
  ⟨3477395,3771828⟩,
  ⟨3477360,3771797⟩,
  ⟨3477325,3771767⟩,
  ⟨3477290,3771736⟩,
  ⟨3477256,3771705⟩,
  ⟨3477221,3771674⟩,
  ⟨3477186,3771644⟩,
  ⟨3477151,3771613⟩,
  ⟨3477116,3771582⟩,
  ⟨3477081,3771551⟩,
  ⟨3477046,3771521⟩,
  ⟨3477011,3771490⟩,
  ⟨3476977,3771459⟩,
  ⟨3476942,3771429⟩,
  ⟨3476907,3771398⟩,
  ⟨3476872,3771367⟩,
  ⟨3476837,3771336⟩,
  ⟨3476802,3771306⟩,
  ⟨3476767,3771275⟩,
  ⟨3476733,3771244⟩,
  ⟨3476698,3771214⟩,
  ⟨3476663,3771183⟩
]

theorem screenB536700Block16224_16256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16224 screenB536700Boundary16256 screenB536700Rows16224_16256 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16224 screenB536700Rows16224_16256 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16256_16288 : List CellEndpoint := [
  ⟨3476628,3771152⟩,
  ⟨3476593,3771122⟩,
  ⟨3476558,3771091⟩,
  ⟨3476523,3771060⟩,
  ⟨3476489,3771029⟩,
  ⟨3476454,3770999⟩,
  ⟨3476419,3770968⟩,
  ⟨3476384,3770937⟩,
  ⟨3476349,3770907⟩,
  ⟨3476314,3770876⟩,
  ⟨3476280,3770845⟩,
  ⟨3476245,3770815⟩,
  ⟨3476210,3770784⟩,
  ⟨3476175,3770753⟩,
  ⟨3476140,3770723⟩,
  ⟨3476105,3770692⟩,
  ⟨3476071,3770661⟩,
  ⟨3476036,3770631⟩,
  ⟨3476001,3770600⟩,
  ⟨3475966,3770569⟩,
  ⟨3475931,3770539⟩,
  ⟨3475896,3770508⟩,
  ⟨3475862,3770477⟩,
  ⟨3475827,3770447⟩,
  ⟨3475792,3770416⟩,
  ⟨3475757,3770385⟩,
  ⟨3475722,3770355⟩,
  ⟨3475688,3770324⟩,
  ⟨3475653,3770293⟩,
  ⟨3475618,3770263⟩,
  ⟨3475583,3770232⟩,
  ⟨3475548,3770201⟩
]

theorem screenB536700Block16256_16288 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16256 screenB536700Boundary16288 screenB536700Rows16256_16288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16256 screenB536700Rows16256_16288 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16288_16320 : List CellEndpoint := [
  ⟨3475514,3770171⟩,
  ⟨3475479,3770140⟩,
  ⟨3475444,3770110⟩,
  ⟨3475409,3770079⟩,
  ⟨3475374,3770048⟩,
  ⟨3475340,3770018⟩,
  ⟨3475305,3769987⟩,
  ⟨3475270,3769956⟩,
  ⟨3475235,3769926⟩,
  ⟨3475200,3769895⟩,
  ⟨3475166,3769864⟩,
  ⟨3475131,3769834⟩,
  ⟨3475096,3769803⟩,
  ⟨3475061,3769773⟩,
  ⟨3475027,3769742⟩,
  ⟨3474992,3769711⟩,
  ⟨3474957,3769681⟩,
  ⟨3474922,3769650⟩,
  ⟨3474888,3769619⟩,
  ⟨3474853,3769589⟩,
  ⟨3474818,3769558⟩,
  ⟨3474783,3769528⟩,
  ⟨3474748,3769497⟩,
  ⟨3474714,3769466⟩,
  ⟨3474679,3769436⟩,
  ⟨3474644,3769405⟩,
  ⟨3474609,3769375⟩,
  ⟨3474575,3769344⟩,
  ⟨3474540,3769313⟩,
  ⟨3474505,3769283⟩,
  ⟨3474470,3769252⟩,
  ⟨3474436,3769222⟩
]

theorem screenB536700Block16288_16320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16288 screenB536700Boundary16320 screenB536700Rows16288_16320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16288 screenB536700Rows16288_16320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16320_16352 : List CellEndpoint := [
  ⟨3474401,3769191⟩,
  ⟨3474366,3769160⟩,
  ⟨3474331,3769130⟩,
  ⟨3474297,3769099⟩,
  ⟨3474262,3769069⟩,
  ⟨3474227,3769038⟩,
  ⟨3474193,3769008⟩,
  ⟨3474158,3768977⟩,
  ⟨3474123,3768946⟩,
  ⟨3474088,3768916⟩,
  ⟨3474054,3768885⟩,
  ⟨3474019,3768855⟩,
  ⟨3473984,3768824⟩,
  ⟨3473949,3768794⟩,
  ⟨3473915,3768763⟩,
  ⟨3473880,3768732⟩,
  ⟨3473845,3768702⟩,
  ⟨3473811,3768671⟩,
  ⟨3473776,3768641⟩,
  ⟨3473741,3768610⟩,
  ⟨3473706,3768580⟩,
  ⟨3473672,3768549⟩,
  ⟨3473637,3768518⟩,
  ⟨3473602,3768488⟩,
  ⟨3473568,3768457⟩,
  ⟨3473533,3768427⟩,
  ⟨3473498,3768396⟩,
  ⟨3473464,3768366⟩,
  ⟨3473429,3768335⟩,
  ⟨3473394,3768305⟩,
  ⟨3473359,3768274⟩,
  ⟨3473325,3768244⟩
]

theorem screenB536700Block16320_16352 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16320 screenB536700Boundary16352 screenB536700Rows16320_16352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16320 screenB536700Rows16320_16352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows16352_16384 : List CellEndpoint := [
  ⟨3473290,3768213⟩,
  ⟨3473255,3768182⟩,
  ⟨3473221,3768152⟩,
  ⟨3473186,3768121⟩,
  ⟨3473151,3768091⟩,
  ⟨3473117,3768060⟩,
  ⟨3473082,3768030⟩,
  ⟨3473047,3767999⟩,
  ⟨3473013,3767969⟩,
  ⟨3472978,3767938⟩,
  ⟨3472943,3767908⟩,
  ⟨3472909,3767877⟩,
  ⟨3472874,3767847⟩,
  ⟨3472839,3767816⟩,
  ⟨3472805,3767786⟩,
  ⟨3472770,3767755⟩,
  ⟨3472735,3767725⟩,
  ⟨3472701,3767694⟩,
  ⟨3472666,3767664⟩,
  ⟨3472631,3767633⟩,
  ⟨3472597,3767603⟩,
  ⟨3472562,3767572⟩,
  ⟨3472527,3767542⟩,
  ⟨3472493,3767511⟩,
  ⟨3472458,3767481⟩,
  ⟨3472423,3767450⟩,
  ⟨3472389,3767420⟩,
  ⟨3472354,3767389⟩,
  ⟨3472319,3767359⟩,
  ⟨3472285,3767328⟩,
  ⟨3472250,3767298⟩,
  ⟨3472215,3767267⟩
]

theorem screenB536700Block16352_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16352 screenB536700Boundary16384 screenB536700Rows16352_16384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 16352 screenB536700Rows16352_16384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows15360_15424 : List CellEndpoint := screenB536700Rows15360_15392++screenB536700Rows15392_15424
theorem screenB536700Block15360_15424 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15360 screenB536700Boundary15424 screenB536700Rows15360_15424 :=
  screenB536700Block15360_15392.append screenB536700Block15392_15424

def screenB536700Rows15424_15488 : List CellEndpoint := screenB536700Rows15424_15456++screenB536700Rows15456_15488
theorem screenB536700Block15424_15488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15424 screenB536700Boundary15488 screenB536700Rows15424_15488 :=
  screenB536700Block15424_15456.append screenB536700Block15456_15488

def screenB536700Rows15360_15488 : List CellEndpoint := screenB536700Rows15360_15424++screenB536700Rows15424_15488
theorem screenB536700Block15360_15488 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15360 screenB536700Boundary15488 screenB536700Rows15360_15488 :=
  screenB536700Block15360_15424.append screenB536700Block15424_15488

def screenB536700Rows15488_15552 : List CellEndpoint := screenB536700Rows15488_15520++screenB536700Rows15520_15552
theorem screenB536700Block15488_15552 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15488 screenB536700Boundary15552 screenB536700Rows15488_15552 :=
  screenB536700Block15488_15520.append screenB536700Block15520_15552

def screenB536700Rows15552_15616 : List CellEndpoint := screenB536700Rows15552_15584++screenB536700Rows15584_15616
theorem screenB536700Block15552_15616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15552 screenB536700Boundary15616 screenB536700Rows15552_15616 :=
  screenB536700Block15552_15584.append screenB536700Block15584_15616

def screenB536700Rows15488_15616 : List CellEndpoint := screenB536700Rows15488_15552++screenB536700Rows15552_15616
theorem screenB536700Block15488_15616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15488 screenB536700Boundary15616 screenB536700Rows15488_15616 :=
  screenB536700Block15488_15552.append screenB536700Block15552_15616

def screenB536700Rows15360_15616 : List CellEndpoint := screenB536700Rows15360_15488++screenB536700Rows15488_15616
theorem screenB536700Block15360_15616 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15360 screenB536700Boundary15616 screenB536700Rows15360_15616 :=
  screenB536700Block15360_15488.append screenB536700Block15488_15616

def screenB536700Rows15616_15680 : List CellEndpoint := screenB536700Rows15616_15648++screenB536700Rows15648_15680
theorem screenB536700Block15616_15680 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15616 screenB536700Boundary15680 screenB536700Rows15616_15680 :=
  screenB536700Block15616_15648.append screenB536700Block15648_15680

def screenB536700Rows15680_15744 : List CellEndpoint := screenB536700Rows15680_15712++screenB536700Rows15712_15744
theorem screenB536700Block15680_15744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15680 screenB536700Boundary15744 screenB536700Rows15680_15744 :=
  screenB536700Block15680_15712.append screenB536700Block15712_15744

def screenB536700Rows15616_15744 : List CellEndpoint := screenB536700Rows15616_15680++screenB536700Rows15680_15744
theorem screenB536700Block15616_15744 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15616 screenB536700Boundary15744 screenB536700Rows15616_15744 :=
  screenB536700Block15616_15680.append screenB536700Block15680_15744

def screenB536700Rows15744_15808 : List CellEndpoint := screenB536700Rows15744_15776++screenB536700Rows15776_15808
theorem screenB536700Block15744_15808 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15744 screenB536700Boundary15808 screenB536700Rows15744_15808 :=
  screenB536700Block15744_15776.append screenB536700Block15776_15808

def screenB536700Rows15808_15872 : List CellEndpoint := screenB536700Rows15808_15840++screenB536700Rows15840_15872
theorem screenB536700Block15808_15872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15808 screenB536700Boundary15872 screenB536700Rows15808_15872 :=
  screenB536700Block15808_15840.append screenB536700Block15840_15872

def screenB536700Rows15744_15872 : List CellEndpoint := screenB536700Rows15744_15808++screenB536700Rows15808_15872
theorem screenB536700Block15744_15872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15744 screenB536700Boundary15872 screenB536700Rows15744_15872 :=
  screenB536700Block15744_15808.append screenB536700Block15808_15872

def screenB536700Rows15616_15872 : List CellEndpoint := screenB536700Rows15616_15744++screenB536700Rows15744_15872
theorem screenB536700Block15616_15872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15616 screenB536700Boundary15872 screenB536700Rows15616_15872 :=
  screenB536700Block15616_15744.append screenB536700Block15744_15872

def screenB536700Rows15360_15872 : List CellEndpoint := screenB536700Rows15360_15616++screenB536700Rows15616_15872
theorem screenB536700Block15360_15872 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15360 screenB536700Boundary15872 screenB536700Rows15360_15872 :=
  screenB536700Block15360_15616.append screenB536700Block15616_15872

def screenB536700Rows15872_15936 : List CellEndpoint := screenB536700Rows15872_15904++screenB536700Rows15904_15936
theorem screenB536700Block15872_15936 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15872 screenB536700Boundary15936 screenB536700Rows15872_15936 :=
  screenB536700Block15872_15904.append screenB536700Block15904_15936

def screenB536700Rows15936_16000 : List CellEndpoint := screenB536700Rows15936_15968++screenB536700Rows15968_16000
theorem screenB536700Block15936_16000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15936 screenB536700Boundary16000 screenB536700Rows15936_16000 :=
  screenB536700Block15936_15968.append screenB536700Block15968_16000

def screenB536700Rows15872_16000 : List CellEndpoint := screenB536700Rows15872_15936++screenB536700Rows15936_16000
theorem screenB536700Block15872_16000 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15872 screenB536700Boundary16000 screenB536700Rows15872_16000 :=
  screenB536700Block15872_15936.append screenB536700Block15936_16000

def screenB536700Rows16000_16064 : List CellEndpoint := screenB536700Rows16000_16032++screenB536700Rows16032_16064
theorem screenB536700Block16000_16064 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16000 screenB536700Boundary16064 screenB536700Rows16000_16064 :=
  screenB536700Block16000_16032.append screenB536700Block16032_16064

def screenB536700Rows16064_16128 : List CellEndpoint := screenB536700Rows16064_16096++screenB536700Rows16096_16128
theorem screenB536700Block16064_16128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16064 screenB536700Boundary16128 screenB536700Rows16064_16128 :=
  screenB536700Block16064_16096.append screenB536700Block16096_16128

def screenB536700Rows16000_16128 : List CellEndpoint := screenB536700Rows16000_16064++screenB536700Rows16064_16128
theorem screenB536700Block16000_16128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16000 screenB536700Boundary16128 screenB536700Rows16000_16128 :=
  screenB536700Block16000_16064.append screenB536700Block16064_16128

def screenB536700Rows15872_16128 : List CellEndpoint := screenB536700Rows15872_16000++screenB536700Rows16000_16128
theorem screenB536700Block15872_16128 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15872 screenB536700Boundary16128 screenB536700Rows15872_16128 :=
  screenB536700Block15872_16000.append screenB536700Block16000_16128

def screenB536700Rows16128_16192 : List CellEndpoint := screenB536700Rows16128_16160++screenB536700Rows16160_16192
theorem screenB536700Block16128_16192 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16128 screenB536700Boundary16192 screenB536700Rows16128_16192 :=
  screenB536700Block16128_16160.append screenB536700Block16160_16192

def screenB536700Rows16192_16256 : List CellEndpoint := screenB536700Rows16192_16224++screenB536700Rows16224_16256
theorem screenB536700Block16192_16256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16192 screenB536700Boundary16256 screenB536700Rows16192_16256 :=
  screenB536700Block16192_16224.append screenB536700Block16224_16256

def screenB536700Rows16128_16256 : List CellEndpoint := screenB536700Rows16128_16192++screenB536700Rows16192_16256
theorem screenB536700Block16128_16256 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16128 screenB536700Boundary16256 screenB536700Rows16128_16256 :=
  screenB536700Block16128_16192.append screenB536700Block16192_16256

def screenB536700Rows16256_16320 : List CellEndpoint := screenB536700Rows16256_16288++screenB536700Rows16288_16320
theorem screenB536700Block16256_16320 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16256 screenB536700Boundary16320 screenB536700Rows16256_16320 :=
  screenB536700Block16256_16288.append screenB536700Block16288_16320

def screenB536700Rows16320_16384 : List CellEndpoint := screenB536700Rows16320_16352++screenB536700Rows16352_16384
theorem screenB536700Block16320_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16320 screenB536700Boundary16384 screenB536700Rows16320_16384 :=
  screenB536700Block16320_16352.append screenB536700Block16352_16384

def screenB536700Rows16256_16384 : List CellEndpoint := screenB536700Rows16256_16320++screenB536700Rows16320_16384
theorem screenB536700Block16256_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16256 screenB536700Boundary16384 screenB536700Rows16256_16384 :=
  screenB536700Block16256_16320.append screenB536700Block16320_16384

def screenB536700Rows16128_16384 : List CellEndpoint := screenB536700Rows16128_16256++screenB536700Rows16256_16384
theorem screenB536700Block16128_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary16128 screenB536700Boundary16384 screenB536700Rows16128_16384 :=
  screenB536700Block16128_16256.append screenB536700Block16256_16384

def screenB536700Rows15872_16384 : List CellEndpoint := screenB536700Rows15872_16128++screenB536700Rows16128_16384
theorem screenB536700Block15872_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15872 screenB536700Boundary16384 screenB536700Rows15872_16384 :=
  screenB536700Block15872_16128.append screenB536700Block16128_16384

def screenB536700Rows15360_16384 : List CellEndpoint := screenB536700Rows15360_15872++screenB536700Rows15872_16384
theorem screenB536700Block15360_16384 : GridCertificateBlock screenB536700Parameters screenB536700Boundary15360 screenB536700Boundary16384 screenB536700Rows15360_16384 :=
  screenB536700Block15360_15872.append screenB536700Block15872_16384

end V8.RealModel.ScreenGrid
