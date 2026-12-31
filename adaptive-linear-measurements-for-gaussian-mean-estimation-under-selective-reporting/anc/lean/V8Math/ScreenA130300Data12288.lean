import V8Math.ScreenA130300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA130300Rows12288_12320 : List CellEndpoint := [
  ⟨3220548,3529768⟩,
  ⟨3220499,3529725⟩,
  ⟨3220451,3529681⟩,
  ⟨3220402,3529638⟩,
  ⟨3220353,3529595⟩,
  ⟨3220305,3529552⟩,
  ⟨3220256,3529509⟩,
  ⟨3220208,3529466⟩,
  ⟨3220159,3529423⟩,
  ⟨3220111,3529380⟩,
  ⟨3220062,3529337⟩,
  ⟨3220013,3529294⟩,
  ⟨3219965,3529251⟩,
  ⟨3219916,3529208⟩,
  ⟨3219868,3529165⟩,
  ⟨3219819,3529122⟩,
  ⟨3219771,3529079⟩,
  ⟨3219722,3529036⟩,
  ⟨3219674,3528993⟩,
  ⟨3219625,3528950⟩,
  ⟨3219577,3528907⟩,
  ⟨3219528,3528864⟩,
  ⟨3219479,3528821⟩,
  ⟨3219431,3528778⟩,
  ⟨3219382,3528735⟩,
  ⟨3219334,3528692⟩,
  ⟨3219285,3528649⟩,
  ⟨3219237,3528606⟩,
  ⟨3219188,3528563⟩,
  ⟨3219140,3528520⟩,
  ⟨3219091,3528477⟩,
  ⟨3219043,3528434⟩
]

theorem screenA130300Block12288_12320 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary12320 screenA130300Rows12288_12320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12288 screenA130300Rows12288_12320 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12320_12352 : List CellEndpoint := [
  ⟨3218994,3528391⟩,
  ⟨3218946,3528348⟩,
  ⟨3218897,3528305⟩,
  ⟨3218849,3528262⟩,
  ⟨3218800,3528219⟩,
  ⟨3218752,3528176⟩,
  ⟨3218703,3528133⟩,
  ⟨3218655,3528090⟩,
  ⟨3218607,3528047⟩,
  ⟨3218558,3528004⟩,
  ⟨3218510,3527962⟩,
  ⟨3218461,3527919⟩,
  ⟨3218413,3527876⟩,
  ⟨3218364,3527833⟩,
  ⟨3218316,3527790⟩,
  ⟨3218267,3527747⟩,
  ⟨3218219,3527704⟩,
  ⟨3218170,3527661⟩,
  ⟨3218122,3527618⟩,
  ⟨3218074,3527575⟩,
  ⟨3218025,3527532⟩,
  ⟨3217977,3527489⟩,
  ⟨3217928,3527447⟩,
  ⟨3217880,3527404⟩,
  ⟨3217831,3527361⟩,
  ⟨3217783,3527318⟩,
  ⟨3217735,3527275⟩,
  ⟨3217686,3527232⟩,
  ⟨3217638,3527189⟩,
  ⟨3217589,3527146⟩,
  ⟨3217541,3527103⟩,
  ⟨3217493,3527061⟩
]

theorem screenA130300Block12320_12352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12320 screenA130300Boundary12352 screenA130300Rows12320_12352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12320 screenA130300Rows12320_12352 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12352_12384 : List CellEndpoint := [
  ⟨3217444,3527018⟩,
  ⟨3217396,3526975⟩,
  ⟨3217347,3526932⟩,
  ⟨3217299,3526889⟩,
  ⟨3217251,3526846⟩,
  ⟨3217202,3526803⟩,
  ⟨3217154,3526760⟩,
  ⟨3217105,3526718⟩,
  ⟨3217057,3526675⟩,
  ⟨3217009,3526632⟩,
  ⟨3216960,3526589⟩,
  ⟨3216912,3526546⟩,
  ⟨3216864,3526503⟩,
  ⟨3216815,3526461⟩,
  ⟨3216767,3526418⟩,
  ⟨3216718,3526375⟩,
  ⟨3216670,3526332⟩,
  ⟨3216622,3526289⟩,
  ⟨3216573,3526246⟩,
  ⟨3216525,3526204⟩,
  ⟨3216477,3526161⟩,
  ⟨3216428,3526118⟩,
  ⟨3216380,3526075⟩,
  ⟨3216332,3526032⟩,
  ⟨3216283,3525990⟩,
  ⟨3216235,3525947⟩,
  ⟨3216187,3525904⟩,
  ⟨3216138,3525861⟩,
  ⟨3216090,3525818⟩,
  ⟨3216042,3525776⟩,
  ⟨3215993,3525733⟩,
  ⟨3215945,3525690⟩
]

theorem screenA130300Block12352_12384 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12352 screenA130300Boundary12384 screenA130300Rows12352_12384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12352 screenA130300Rows12352_12384 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12384_12416 : List CellEndpoint := [
  ⟨3215897,3525647⟩,
  ⟨3215849,3525605⟩,
  ⟨3215800,3525562⟩,
  ⟨3215752,3525519⟩,
  ⟨3215704,3525476⟩,
  ⟨3215655,3525434⟩,
  ⟨3215607,3525391⟩,
  ⟨3215559,3525348⟩,
  ⟨3215510,3525305⟩,
  ⟨3215462,3525262⟩,
  ⟨3215414,3525220⟩,
  ⟨3215366,3525177⟩,
  ⟨3215317,3525134⟩,
  ⟨3215269,3525092⟩,
  ⟨3215221,3525049⟩,
  ⟨3215173,3525006⟩,
  ⟨3215124,3524963⟩,
  ⟨3215076,3524921⟩,
  ⟨3215028,3524878⟩,
  ⟨3214979,3524835⟩,
  ⟨3214931,3524792⟩,
  ⟨3214883,3524750⟩,
  ⟨3214835,3524707⟩,
  ⟨3214786,3524664⟩,
  ⟨3214738,3524622⟩,
  ⟨3214690,3524579⟩,
  ⟨3214642,3524536⟩,
  ⟨3214593,3524494⟩,
  ⟨3214545,3524451⟩,
  ⟨3214497,3524408⟩,
  ⟨3214449,3524365⟩,
  ⟨3214401,3524323⟩
]

theorem screenA130300Block12384_12416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12384 screenA130300Boundary12416 screenA130300Rows12384_12416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12384 screenA130300Rows12384_12416 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12416_12448 : List CellEndpoint := [
  ⟨3214352,3524280⟩,
  ⟨3214304,3524237⟩,
  ⟨3214256,3524195⟩,
  ⟨3214208,3524152⟩,
  ⟨3214159,3524109⟩,
  ⟨3214111,3524067⟩,
  ⟨3214063,3524024⟩,
  ⟨3214015,3523981⟩,
  ⟨3213967,3523939⟩,
  ⟨3213918,3523896⟩,
  ⟨3213870,3523853⟩,
  ⟨3213822,3523811⟩,
  ⟨3213774,3523768⟩,
  ⟨3213726,3523726⟩,
  ⟨3213678,3523683⟩,
  ⟨3213629,3523640⟩,
  ⟨3213581,3523598⟩,
  ⟨3213533,3523555⟩,
  ⟨3213485,3523512⟩,
  ⟨3213437,3523470⟩,
  ⟨3213389,3523427⟩,
  ⟨3213340,3523384⟩,
  ⟨3213292,3523342⟩,
  ⟨3213244,3523299⟩,
  ⟨3213196,3523257⟩,
  ⟨3213148,3523214⟩,
  ⟨3213100,3523171⟩,
  ⟨3213052,3523129⟩,
  ⟨3213003,3523086⟩,
  ⟨3212955,3523044⟩,
  ⟨3212907,3523001⟩,
  ⟨3212859,3522958⟩
]

theorem screenA130300Block12416_12448 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12416 screenA130300Boundary12448 screenA130300Rows12416_12448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12416 screenA130300Rows12416_12448 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12448_12480 : List CellEndpoint := [
  ⟨3212811,3522916⟩,
  ⟨3212763,3522873⟩,
  ⟨3212715,3522831⟩,
  ⟨3212667,3522788⟩,
  ⟨3212618,3522746⟩,
  ⟨3212570,3522703⟩,
  ⟨3212522,3522660⟩,
  ⟨3212474,3522618⟩,
  ⟨3212426,3522575⟩,
  ⟨3212378,3522533⟩,
  ⟨3212330,3522490⟩,
  ⟨3212282,3522448⟩,
  ⟨3212234,3522405⟩,
  ⟨3212186,3522363⟩,
  ⟨3212138,3522320⟩,
  ⟨3212089,3522277⟩,
  ⟨3212041,3522235⟩,
  ⟨3211993,3522192⟩,
  ⟨3211945,3522150⟩,
  ⟨3211897,3522107⟩,
  ⟨3211849,3522065⟩,
  ⟨3211801,3522022⟩,
  ⟨3211753,3521980⟩,
  ⟨3211705,3521937⟩,
  ⟨3211657,3521895⟩,
  ⟨3211609,3521852⟩,
  ⟨3211561,3521810⟩,
  ⟨3211513,3521767⟩,
  ⟨3211465,3521725⟩,
  ⟨3211417,3521682⟩,
  ⟨3211369,3521640⟩,
  ⟨3211321,3521597⟩
]

theorem screenA130300Block12448_12480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12448 screenA130300Boundary12480 screenA130300Rows12448_12480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12448 screenA130300Rows12448_12480 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12480_12512 : List CellEndpoint := [
  ⟨3211273,3521555⟩,
  ⟨3211225,3521512⟩,
  ⟨3211176,3521470⟩,
  ⟨3211128,3521427⟩,
  ⟨3211080,3521385⟩,
  ⟨3211032,3521342⟩,
  ⟨3210984,3521300⟩,
  ⟨3210936,3521257⟩,
  ⟨3210888,3521215⟩,
  ⟨3210840,3521172⟩,
  ⟨3210792,3521130⟩,
  ⟨3210744,3521088⟩,
  ⟨3210696,3521045⟩,
  ⟨3210648,3521003⟩,
  ⟨3210600,3520960⟩,
  ⟨3210552,3520918⟩,
  ⟨3210504,3520875⟩,
  ⟨3210456,3520833⟩,
  ⟨3210408,3520790⟩,
  ⟨3210360,3520748⟩,
  ⟨3210312,3520706⟩,
  ⟨3210265,3520663⟩,
  ⟨3210217,3520621⟩,
  ⟨3210169,3520578⟩,
  ⟨3210121,3520536⟩,
  ⟨3210073,3520493⟩,
  ⟨3210025,3520451⟩,
  ⟨3209977,3520409⟩,
  ⟨3209929,3520366⟩,
  ⟨3209881,3520324⟩,
  ⟨3209833,3520281⟩,
  ⟨3209785,3520239⟩
]

theorem screenA130300Block12480_12512 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12480 screenA130300Boundary12512 screenA130300Rows12480_12512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12480 screenA130300Rows12480_12512 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12512_12544 : List CellEndpoint := [
  ⟨3209737,3520197⟩,
  ⟨3209689,3520154⟩,
  ⟨3209641,3520112⟩,
  ⟨3209593,3520069⟩,
  ⟨3209545,3520027⟩,
  ⟨3209497,3519985⟩,
  ⟨3209449,3519942⟩,
  ⟨3209402,3519900⟩,
  ⟨3209354,3519858⟩,
  ⟨3209306,3519815⟩,
  ⟨3209258,3519773⟩,
  ⟨3209210,3519730⟩,
  ⟨3209162,3519688⟩,
  ⟨3209114,3519646⟩,
  ⟨3209066,3519603⟩,
  ⟨3209018,3519561⟩,
  ⟨3208970,3519519⟩,
  ⟨3208922,3519476⟩,
  ⟨3208875,3519434⟩,
  ⟨3208827,3519392⟩,
  ⟨3208779,3519349⟩,
  ⟨3208731,3519307⟩,
  ⟨3208683,3519265⟩,
  ⟨3208635,3519222⟩,
  ⟨3208587,3519180⟩,
  ⟨3208539,3519138⟩,
  ⟨3208491,3519095⟩,
  ⟨3208444,3519053⟩,
  ⟨3208396,3519011⟩,
  ⟨3208348,3518968⟩,
  ⟨3208300,3518926⟩,
  ⟨3208252,3518884⟩
]

theorem screenA130300Block12512_12544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12512 screenA130300Boundary12544 screenA130300Rows12512_12544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12512 screenA130300Rows12512_12544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12544_12576 : List CellEndpoint := [
  ⟨3208204,3518841⟩,
  ⟨3208156,3518799⟩,
  ⟨3208109,3518757⟩,
  ⟨3208061,3518715⟩,
  ⟨3208013,3518672⟩,
  ⟨3207965,3518630⟩,
  ⟨3207917,3518588⟩,
  ⟨3207869,3518545⟩,
  ⟨3207822,3518503⟩,
  ⟨3207774,3518461⟩,
  ⟨3207726,3518419⟩,
  ⟨3207678,3518376⟩,
  ⟨3207630,3518334⟩,
  ⟨3207583,3518292⟩,
  ⟨3207535,3518250⟩,
  ⟨3207487,3518207⟩,
  ⟨3207439,3518165⟩,
  ⟨3207391,3518123⟩,
  ⟨3207344,3518081⟩,
  ⟨3207296,3518038⟩,
  ⟨3207248,3517996⟩,
  ⟨3207200,3517954⟩,
  ⟨3207152,3517912⟩,
  ⟨3207105,3517869⟩,
  ⟨3207057,3517827⟩,
  ⟨3207009,3517785⟩,
  ⟨3206961,3517743⟩,
  ⟨3206913,3517700⟩,
  ⟨3206866,3517658⟩,
  ⟨3206818,3517616⟩,
  ⟨3206770,3517574⟩,
  ⟨3206722,3517532⟩
]

theorem screenA130300Block12544_12576 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12544 screenA130300Boundary12576 screenA130300Rows12544_12576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12544 screenA130300Rows12544_12576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12576_12608 : List CellEndpoint := [
  ⟨3206675,3517489⟩,
  ⟨3206627,3517447⟩,
  ⟨3206579,3517405⟩,
  ⟨3206531,3517363⟩,
  ⟨3206484,3517321⟩,
  ⟨3206436,3517278⟩,
  ⟨3206388,3517236⟩,
  ⟨3206340,3517194⟩,
  ⟨3206293,3517152⟩,
  ⟨3206245,3517110⟩,
  ⟨3206197,3517067⟩,
  ⟨3206149,3517025⟩,
  ⟨3206102,3516983⟩,
  ⟨3206054,3516941⟩,
  ⟨3206006,3516899⟩,
  ⟨3205958,3516857⟩,
  ⟨3205911,3516814⟩,
  ⟨3205863,3516772⟩,
  ⟨3205815,3516730⟩,
  ⟨3205768,3516688⟩,
  ⟨3205720,3516646⟩,
  ⟨3205672,3516604⟩,
  ⟨3205625,3516561⟩,
  ⟨3205577,3516519⟩,
  ⟨3205529,3516477⟩,
  ⟨3205481,3516435⟩,
  ⟨3205434,3516393⟩,
  ⟨3205386,3516351⟩,
  ⟨3205338,3516309⟩,
  ⟨3205291,3516267⟩,
  ⟨3205243,3516224⟩,
  ⟨3205195,3516182⟩
]

theorem screenA130300Block12576_12608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12576 screenA130300Boundary12608 screenA130300Rows12576_12608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12576 screenA130300Rows12576_12608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12608_12640 : List CellEndpoint := [
  ⟨3205148,3516140⟩,
  ⟨3205100,3516098⟩,
  ⟨3205052,3516056⟩,
  ⟨3205005,3516014⟩,
  ⟨3204957,3515972⟩,
  ⟨3204909,3515930⟩,
  ⟨3204862,3515888⟩,
  ⟨3204814,3515845⟩,
  ⟨3204766,3515803⟩,
  ⟨3204719,3515761⟩,
  ⟨3204671,3515719⟩,
  ⟨3204623,3515677⟩,
  ⟨3204576,3515635⟩,
  ⟨3204528,3515593⟩,
  ⟨3204481,3515551⟩,
  ⟨3204433,3515509⟩,
  ⟨3204385,3515467⟩,
  ⟨3204338,3515425⟩,
  ⟨3204290,3515383⟩,
  ⟨3204242,3515341⟩,
  ⟨3204195,3515298⟩,
  ⟨3204147,3515256⟩,
  ⟨3204100,3515214⟩,
  ⟨3204052,3515172⟩,
  ⟨3204004,3515130⟩,
  ⟨3203957,3515088⟩,
  ⟨3203909,3515046⟩,
  ⟨3203862,3515004⟩,
  ⟨3203814,3514962⟩,
  ⟨3203766,3514920⟩,
  ⟨3203719,3514878⟩,
  ⟨3203671,3514836⟩
]

theorem screenA130300Block12608_12640 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12608 screenA130300Boundary12640 screenA130300Rows12608_12640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12608 screenA130300Rows12608_12640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12640_12672 : List CellEndpoint := [
  ⟨3203624,3514794⟩,
  ⟨3203576,3514752⟩,
  ⟨3203529,3514710⟩,
  ⟨3203481,3514668⟩,
  ⟨3203433,3514626⟩,
  ⟨3203386,3514584⟩,
  ⟨3203338,3514542⟩,
  ⟨3203291,3514500⟩,
  ⟨3203243,3514458⟩,
  ⟨3203196,3514416⟩,
  ⟨3203148,3514374⟩,
  ⟨3203101,3514332⟩,
  ⟨3203053,3514290⟩,
  ⟨3203005,3514248⟩,
  ⟨3202958,3514206⟩,
  ⟨3202910,3514164⟩,
  ⟨3202863,3514122⟩,
  ⟨3202815,3514080⟩,
  ⟨3202768,3514038⟩,
  ⟨3202720,3513996⟩,
  ⟨3202673,3513954⟩,
  ⟨3202625,3513912⟩,
  ⟨3202578,3513870⟩,
  ⟨3202530,3513828⟩,
  ⟨3202483,3513786⟩,
  ⟨3202435,3513744⟩,
  ⟨3202388,3513702⟩,
  ⟨3202340,3513660⟩,
  ⟨3202293,3513619⟩,
  ⟨3202245,3513577⟩,
  ⟨3202198,3513535⟩,
  ⟨3202150,3513493⟩
]

theorem screenA130300Block12640_12672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12640 screenA130300Boundary12672 screenA130300Rows12640_12672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12640 screenA130300Rows12640_12672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12672_12704 : List CellEndpoint := [
  ⟨3202103,3513451⟩,
  ⟨3202055,3513409⟩,
  ⟨3202008,3513367⟩,
  ⟨3201960,3513325⟩,
  ⟨3201913,3513283⟩,
  ⟨3201865,3513241⟩,
  ⟨3201818,3513199⟩,
  ⟨3201770,3513157⟩,
  ⟨3201723,3513115⟩,
  ⟨3201675,3513074⟩,
  ⟨3201628,3513032⟩,
  ⟨3201580,3512990⟩,
  ⟨3201533,3512948⟩,
  ⟨3201486,3512906⟩,
  ⟨3201438,3512864⟩,
  ⟨3201391,3512822⟩,
  ⟨3201343,3512780⟩,
  ⟨3201296,3512738⟩,
  ⟨3201248,3512696⟩,
  ⟨3201201,3512655⟩,
  ⟨3201153,3512613⟩,
  ⟨3201106,3512571⟩,
  ⟨3201059,3512529⟩,
  ⟨3201011,3512487⟩,
  ⟨3200964,3512445⟩,
  ⟨3200916,3512403⟩,
  ⟨3200869,3512362⟩,
  ⟨3200821,3512320⟩,
  ⟨3200774,3512278⟩,
  ⟨3200727,3512236⟩,
  ⟨3200679,3512194⟩,
  ⟨3200632,3512152⟩
]

theorem screenA130300Block12672_12704 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12672 screenA130300Boundary12704 screenA130300Rows12672_12704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12672 screenA130300Rows12672_12704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12704_12736 : List CellEndpoint := [
  ⟨3200584,3512110⟩,
  ⟨3200537,3512069⟩,
  ⟨3200490,3512027⟩,
  ⟨3200442,3511985⟩,
  ⟨3200395,3511943⟩,
  ⟨3200347,3511901⟩,
  ⟨3200300,3511859⟩,
  ⟨3200253,3511818⟩,
  ⟨3200205,3511776⟩,
  ⟨3200158,3511734⟩,
  ⟨3200110,3511692⟩,
  ⟨3200063,3511650⟩,
  ⟨3200016,3511609⟩,
  ⟨3199968,3511567⟩,
  ⟨3199921,3511525⟩,
  ⟨3199874,3511483⟩,
  ⟨3199826,3511441⟩,
  ⟨3199779,3511400⟩,
  ⟨3199731,3511358⟩,
  ⟨3199684,3511316⟩,
  ⟨3199637,3511274⟩,
  ⟨3199589,3511232⟩,
  ⟨3199542,3511191⟩,
  ⟨3199495,3511149⟩,
  ⟨3199447,3511107⟩,
  ⟨3199400,3511065⟩,
  ⟨3199353,3511024⟩,
  ⟨3199305,3510982⟩,
  ⟨3199258,3510940⟩,
  ⟨3199211,3510898⟩,
  ⟨3199163,3510857⟩,
  ⟨3199116,3510815⟩
]

theorem screenA130300Block12704_12736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12704 screenA130300Boundary12736 screenA130300Rows12704_12736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12704 screenA130300Rows12704_12736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12736_12768 : List CellEndpoint := [
  ⟨3199069,3510773⟩,
  ⟨3199021,3510731⟩,
  ⟨3198974,3510690⟩,
  ⟨3198927,3510648⟩,
  ⟨3198880,3510606⟩,
  ⟨3198832,3510564⟩,
  ⟨3198785,3510523⟩,
  ⟨3198738,3510481⟩,
  ⟨3198690,3510439⟩,
  ⟨3198643,3510397⟩,
  ⟨3198596,3510356⟩,
  ⟨3198549,3510314⟩,
  ⟨3198501,3510272⟩,
  ⟨3198454,3510231⟩,
  ⟨3198407,3510189⟩,
  ⟨3198359,3510147⟩,
  ⟨3198312,3510105⟩,
  ⟨3198265,3510064⟩,
  ⟨3198218,3510022⟩,
  ⟨3198170,3509980⟩,
  ⟨3198123,3509939⟩,
  ⟨3198076,3509897⟩,
  ⟨3198029,3509855⟩,
  ⟨3197981,3509814⟩,
  ⟨3197934,3509772⟩,
  ⟨3197887,3509730⟩,
  ⟨3197840,3509689⟩,
  ⟨3197792,3509647⟩,
  ⟨3197745,3509605⟩,
  ⟨3197698,3509564⟩,
  ⟨3197651,3509522⟩,
  ⟨3197603,3509480⟩
]

theorem screenA130300Block12736_12768 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12736 screenA130300Boundary12768 screenA130300Rows12736_12768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12736 screenA130300Rows12736_12768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12768_12800 : List CellEndpoint := [
  ⟨3197556,3509439⟩,
  ⟨3197509,3509397⟩,
  ⟨3197462,3509355⟩,
  ⟨3197415,3509314⟩,
  ⟨3197367,3509272⟩,
  ⟨3197320,3509230⟩,
  ⟨3197273,3509189⟩,
  ⟨3197226,3509147⟩,
  ⟨3197179,3509105⟩,
  ⟨3197131,3509064⟩,
  ⟨3197084,3509022⟩,
  ⟨3197037,3508981⟩,
  ⟨3196990,3508939⟩,
  ⟨3196943,3508897⟩,
  ⟨3196895,3508856⟩,
  ⟨3196848,3508814⟩,
  ⟨3196801,3508772⟩,
  ⟨3196754,3508731⟩,
  ⟨3196707,3508689⟩,
  ⟨3196659,3508648⟩,
  ⟨3196612,3508606⟩,
  ⟨3196565,3508564⟩,
  ⟨3196518,3508523⟩,
  ⟨3196471,3508481⟩,
  ⟨3196424,3508440⟩,
  ⟨3196376,3508398⟩,
  ⟨3196329,3508357⟩,
  ⟨3196282,3508315⟩,
  ⟨3196235,3508273⟩,
  ⟨3196188,3508232⟩,
  ⟨3196141,3508190⟩,
  ⟨3196093,3508149⟩
]

theorem screenA130300Block12768_12800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12768 screenA130300Boundary12800 screenA130300Rows12768_12800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 98000 100 92 1850000 12768 screenA130300Rows12768_12800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA130300Rows12288_12352 : List CellEndpoint := screenA130300Rows12288_12320++screenA130300Rows12320_12352
theorem screenA130300Block12288_12352 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary12352 screenA130300Rows12288_12352 :=
  screenA130300Block12288_12320.append screenA130300Block12320_12352

def screenA130300Rows12352_12416 : List CellEndpoint := screenA130300Rows12352_12384++screenA130300Rows12384_12416
theorem screenA130300Block12352_12416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12352 screenA130300Boundary12416 screenA130300Rows12352_12416 :=
  screenA130300Block12352_12384.append screenA130300Block12384_12416

def screenA130300Rows12288_12416 : List CellEndpoint := screenA130300Rows12288_12352++screenA130300Rows12352_12416
theorem screenA130300Block12288_12416 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary12416 screenA130300Rows12288_12416 :=
  screenA130300Block12288_12352.append screenA130300Block12352_12416

def screenA130300Rows12416_12480 : List CellEndpoint := screenA130300Rows12416_12448++screenA130300Rows12448_12480
theorem screenA130300Block12416_12480 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12416 screenA130300Boundary12480 screenA130300Rows12416_12480 :=
  screenA130300Block12416_12448.append screenA130300Block12448_12480

def screenA130300Rows12480_12544 : List CellEndpoint := screenA130300Rows12480_12512++screenA130300Rows12512_12544
theorem screenA130300Block12480_12544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12480 screenA130300Boundary12544 screenA130300Rows12480_12544 :=
  screenA130300Block12480_12512.append screenA130300Block12512_12544

def screenA130300Rows12416_12544 : List CellEndpoint := screenA130300Rows12416_12480++screenA130300Rows12480_12544
theorem screenA130300Block12416_12544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12416 screenA130300Boundary12544 screenA130300Rows12416_12544 :=
  screenA130300Block12416_12480.append screenA130300Block12480_12544

def screenA130300Rows12288_12544 : List CellEndpoint := screenA130300Rows12288_12416++screenA130300Rows12416_12544
theorem screenA130300Block12288_12544 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary12544 screenA130300Rows12288_12544 :=
  screenA130300Block12288_12416.append screenA130300Block12416_12544

def screenA130300Rows12544_12608 : List CellEndpoint := screenA130300Rows12544_12576++screenA130300Rows12576_12608
theorem screenA130300Block12544_12608 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12544 screenA130300Boundary12608 screenA130300Rows12544_12608 :=
  screenA130300Block12544_12576.append screenA130300Block12576_12608

def screenA130300Rows12608_12672 : List CellEndpoint := screenA130300Rows12608_12640++screenA130300Rows12640_12672
theorem screenA130300Block12608_12672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12608 screenA130300Boundary12672 screenA130300Rows12608_12672 :=
  screenA130300Block12608_12640.append screenA130300Block12640_12672

def screenA130300Rows12544_12672 : List CellEndpoint := screenA130300Rows12544_12608++screenA130300Rows12608_12672
theorem screenA130300Block12544_12672 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12544 screenA130300Boundary12672 screenA130300Rows12544_12672 :=
  screenA130300Block12544_12608.append screenA130300Block12608_12672

def screenA130300Rows12672_12736 : List CellEndpoint := screenA130300Rows12672_12704++screenA130300Rows12704_12736
theorem screenA130300Block12672_12736 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12672 screenA130300Boundary12736 screenA130300Rows12672_12736 :=
  screenA130300Block12672_12704.append screenA130300Block12704_12736

def screenA130300Rows12736_12800 : List CellEndpoint := screenA130300Rows12736_12768++screenA130300Rows12768_12800
theorem screenA130300Block12736_12800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12736 screenA130300Boundary12800 screenA130300Rows12736_12800 :=
  screenA130300Block12736_12768.append screenA130300Block12768_12800

def screenA130300Rows12672_12800 : List CellEndpoint := screenA130300Rows12672_12736++screenA130300Rows12736_12800
theorem screenA130300Block12672_12800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12672 screenA130300Boundary12800 screenA130300Rows12672_12800 :=
  screenA130300Block12672_12736.append screenA130300Block12736_12800

def screenA130300Rows12544_12800 : List CellEndpoint := screenA130300Rows12544_12672++screenA130300Rows12672_12800
theorem screenA130300Block12544_12800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12544 screenA130300Boundary12800 screenA130300Rows12544_12800 :=
  screenA130300Block12544_12672.append screenA130300Block12672_12800

def screenA130300Rows12288_12800 : List CellEndpoint := screenA130300Rows12288_12544++screenA130300Rows12544_12800
theorem screenA130300Block12288_12800 : GridCertificateBlock screenA130300Parameters screenA130300Boundary12288 screenA130300Boundary12800 screenA130300Rows12288_12800 :=
  screenA130300Block12288_12544.append screenA130300Block12544_12800

end V8.RealModel.ScreenGrid
