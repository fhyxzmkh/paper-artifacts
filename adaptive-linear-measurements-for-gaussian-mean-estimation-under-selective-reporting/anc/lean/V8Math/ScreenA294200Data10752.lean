import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows10752_10784 : List CellEndpoint := [
  ⟨3533518,3815906⟩,
  ⟨3533468,3815860⟩,
  ⟨3533418,3815814⟩,
  ⟨3533368,3815768⟩,
  ⟨3533318,3815722⟩,
  ⟨3533268,3815676⟩,
  ⟨3533218,3815631⟩,
  ⟨3533168,3815585⟩,
  ⟨3533118,3815539⟩,
  ⟨3533068,3815493⟩,
  ⟨3533018,3815447⟩,
  ⟨3532968,3815401⟩,
  ⟨3532918,3815355⟩,
  ⟨3532868,3815309⟩,
  ⟨3532818,3815263⟩,
  ⟨3532768,3815218⟩,
  ⟨3532718,3815172⟩,
  ⟨3532668,3815126⟩,
  ⟨3532618,3815080⟩,
  ⟨3532568,3815034⟩,
  ⟨3532519,3814988⟩,
  ⟨3532469,3814942⟩,
  ⟨3532419,3814897⟩,
  ⟨3532369,3814851⟩,
  ⟨3532319,3814805⟩,
  ⟨3532269,3814759⟩,
  ⟨3532219,3814713⟩,
  ⟨3532169,3814667⟩,
  ⟨3532119,3814622⟩,
  ⟨3532069,3814576⟩,
  ⟨3532019,3814530⟩,
  ⟨3531969,3814484⟩
]

theorem screenA294200Block10752_10784 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10752 screenA294200Boundary10784 screenA294200Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10752 screenA294200Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10784_10816 : List CellEndpoint := [
  ⟨3531919,3814438⟩,
  ⟨3531869,3814393⟩,
  ⟨3531820,3814347⟩,
  ⟨3531770,3814301⟩,
  ⟨3531720,3814255⟩,
  ⟨3531670,3814209⟩,
  ⟨3531620,3814164⟩,
  ⟨3531570,3814118⟩,
  ⟨3531520,3814072⟩,
  ⟨3531470,3814026⟩,
  ⟨3531420,3813981⟩,
  ⟨3531371,3813935⟩,
  ⟨3531321,3813889⟩,
  ⟨3531271,3813843⟩,
  ⟨3531221,3813798⟩,
  ⟨3531171,3813752⟩,
  ⟨3531121,3813706⟩,
  ⟨3531071,3813660⟩,
  ⟨3531022,3813615⟩,
  ⟨3530972,3813569⟩,
  ⟨3530922,3813523⟩,
  ⟨3530872,3813477⟩,
  ⟨3530822,3813432⟩,
  ⟨3530772,3813386⟩,
  ⟨3530723,3813340⟩,
  ⟨3530673,3813294⟩,
  ⟨3530623,3813249⟩,
  ⟨3530573,3813203⟩,
  ⟨3530523,3813157⟩,
  ⟨3530473,3813112⟩,
  ⟨3530424,3813066⟩,
  ⟨3530374,3813020⟩
]

theorem screenA294200Block10784_10816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10784 screenA294200Boundary10816 screenA294200Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10784 screenA294200Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10816_10848 : List CellEndpoint := [
  ⟨3530324,3812975⟩,
  ⟨3530274,3812929⟩,
  ⟨3530225,3812883⟩,
  ⟨3530175,3812838⟩,
  ⟨3530125,3812792⟩,
  ⟨3530075,3812746⟩,
  ⟨3530025,3812701⟩,
  ⟨3529976,3812655⟩,
  ⟨3529926,3812609⟩,
  ⟨3529876,3812564⟩,
  ⟨3529826,3812518⟩,
  ⟨3529777,3812472⟩,
  ⟨3529727,3812427⟩,
  ⟨3529677,3812381⟩,
  ⟨3529627,3812335⟩,
  ⟨3529578,3812290⟩,
  ⟨3529528,3812244⟩,
  ⟨3529478,3812199⟩,
  ⟨3529428,3812153⟩,
  ⟨3529379,3812107⟩,
  ⟨3529329,3812062⟩,
  ⟨3529279,3812016⟩,
  ⟨3529230,3811970⟩,
  ⟨3529180,3811925⟩,
  ⟨3529130,3811879⟩,
  ⟨3529080,3811834⟩,
  ⟨3529031,3811788⟩,
  ⟨3528981,3811742⟩,
  ⟨3528931,3811697⟩,
  ⟨3528882,3811651⟩,
  ⟨3528832,3811606⟩,
  ⟨3528782,3811560⟩
]

theorem screenA294200Block10816_10848 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10816 screenA294200Boundary10848 screenA294200Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10816 screenA294200Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10848_10880 : List CellEndpoint := [
  ⟨3528733,3811515⟩,
  ⟨3528683,3811469⟩,
  ⟨3528633,3811423⟩,
  ⟨3528584,3811378⟩,
  ⟨3528534,3811332⟩,
  ⟨3528484,3811287⟩,
  ⟨3528435,3811241⟩,
  ⟨3528385,3811196⟩,
  ⟨3528335,3811150⟩,
  ⟨3528286,3811105⟩,
  ⟨3528236,3811059⟩,
  ⟨3528186,3811014⟩,
  ⟨3528137,3810968⟩,
  ⟨3528087,3810923⟩,
  ⟨3528037,3810877⟩,
  ⟨3527988,3810832⟩,
  ⟨3527938,3810786⟩,
  ⟨3527889,3810741⟩,
  ⟨3527839,3810695⟩,
  ⟨3527789,3810650⟩,
  ⟨3527740,3810604⟩,
  ⟨3527690,3810559⟩,
  ⟨3527641,3810513⟩,
  ⟨3527591,3810468⟩,
  ⟨3527541,3810422⟩,
  ⟨3527492,3810377⟩,
  ⟨3527442,3810331⟩,
  ⟨3527393,3810286⟩,
  ⟨3527343,3810240⟩,
  ⟨3527294,3810195⟩,
  ⟨3527244,3810149⟩,
  ⟨3527194,3810104⟩
]

theorem screenA294200Block10848_10880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10848 screenA294200Boundary10880 screenA294200Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10848 screenA294200Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10880_10912 : List CellEndpoint := [
  ⟨3527145,3810058⟩,
  ⟨3527095,3810013⟩,
  ⟨3527046,3809968⟩,
  ⟨3526996,3809922⟩,
  ⟨3526947,3809877⟩,
  ⟨3526897,3809831⟩,
  ⟨3526848,3809786⟩,
  ⟨3526798,3809740⟩,
  ⟨3526749,3809695⟩,
  ⟨3526699,3809650⟩,
  ⟨3526649,3809604⟩,
  ⟨3526600,3809559⟩,
  ⟨3526550,3809513⟩,
  ⟨3526501,3809468⟩,
  ⟨3526451,3809423⟩,
  ⟨3526402,3809377⟩,
  ⟨3526352,3809332⟩,
  ⟨3526303,3809286⟩,
  ⟨3526253,3809241⟩,
  ⟨3526204,3809196⟩,
  ⟨3526154,3809150⟩,
  ⟨3526105,3809105⟩,
  ⟨3526056,3809060⟩,
  ⟨3526006,3809014⟩,
  ⟨3525957,3808969⟩,
  ⟨3525907,3808923⟩,
  ⟨3525858,3808878⟩,
  ⟨3525808,3808833⟩,
  ⟨3525759,3808787⟩,
  ⟨3525709,3808742⟩,
  ⟨3525660,3808697⟩,
  ⟨3525610,3808651⟩
]

theorem screenA294200Block10880_10912 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10880 screenA294200Boundary10912 screenA294200Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10880 screenA294200Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10912_10944 : List CellEndpoint := [
  ⟨3525561,3808606⟩,
  ⟨3525511,3808561⟩,
  ⟨3525462,3808515⟩,
  ⟨3525413,3808470⟩,
  ⟨3525363,3808425⟩,
  ⟨3525314,3808379⟩,
  ⟨3525264,3808334⟩,
  ⟨3525215,3808289⟩,
  ⟨3525166,3808244⟩,
  ⟨3525116,3808198⟩,
  ⟨3525067,3808153⟩,
  ⟨3525017,3808108⟩,
  ⟨3524968,3808062⟩,
  ⟨3524919,3808017⟩,
  ⟨3524869,3807972⟩,
  ⟨3524820,3807927⟩,
  ⟨3524770,3807881⟩,
  ⟨3524721,3807836⟩,
  ⟨3524672,3807791⟩,
  ⟨3524622,3807745⟩,
  ⟨3524573,3807700⟩,
  ⟨3524523,3807655⟩,
  ⟨3524474,3807610⟩,
  ⟨3524425,3807564⟩,
  ⟨3524375,3807519⟩,
  ⟨3524326,3807474⟩,
  ⟨3524277,3807429⟩,
  ⟨3524227,3807384⟩,
  ⟨3524178,3807338⟩,
  ⟨3524129,3807293⟩,
  ⟨3524079,3807248⟩,
  ⟨3524030,3807203⟩
]

theorem screenA294200Block10912_10944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10912 screenA294200Boundary10944 screenA294200Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10912 screenA294200Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10944_10976 : List CellEndpoint := [
  ⟨3523981,3807157⟩,
  ⟨3523931,3807112⟩,
  ⟨3523882,3807067⟩,
  ⟨3523833,3807022⟩,
  ⟨3523783,3806977⟩,
  ⟨3523734,3806931⟩,
  ⟨3523685,3806886⟩,
  ⟨3523635,3806841⟩,
  ⟨3523586,3806796⟩,
  ⟨3523537,3806751⟩,
  ⟨3523488,3806705⟩,
  ⟨3523438,3806660⟩,
  ⟨3523389,3806615⟩,
  ⟨3523340,3806570⟩,
  ⟨3523290,3806525⟩,
  ⟨3523241,3806480⟩,
  ⟨3523192,3806435⟩,
  ⟨3523143,3806389⟩,
  ⟨3523093,3806344⟩,
  ⟨3523044,3806299⟩,
  ⟨3522995,3806254⟩,
  ⟨3522946,3806209⟩,
  ⟨3522896,3806164⟩,
  ⟨3522847,3806119⟩,
  ⟨3522798,3806073⟩,
  ⟨3522749,3806028⟩,
  ⟨3522699,3805983⟩,
  ⟨3522650,3805938⟩,
  ⟨3522601,3805893⟩,
  ⟨3522552,3805848⟩,
  ⟨3522503,3805803⟩,
  ⟨3522453,3805758⟩
]

theorem screenA294200Block10944_10976 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10944 screenA294200Boundary10976 screenA294200Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10944 screenA294200Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10976_11008 : List CellEndpoint := [
  ⟨3522404,3805713⟩,
  ⟨3522355,3805667⟩,
  ⟨3522306,3805622⟩,
  ⟨3522256,3805577⟩,
  ⟨3522207,3805532⟩,
  ⟨3522158,3805487⟩,
  ⟨3522109,3805442⟩,
  ⟨3522060,3805397⟩,
  ⟨3522011,3805352⟩,
  ⟨3521961,3805307⟩,
  ⟨3521912,3805262⟩,
  ⟨3521863,3805217⟩,
  ⟨3521814,3805172⟩,
  ⟨3521765,3805127⟩,
  ⟨3521715,3805082⟩,
  ⟨3521666,3805037⟩,
  ⟨3521617,3804991⟩,
  ⟨3521568,3804946⟩,
  ⟨3521519,3804901⟩,
  ⟨3521470,3804856⟩,
  ⟨3521421,3804811⟩,
  ⟨3521371,3804766⟩,
  ⟨3521322,3804721⟩,
  ⟨3521273,3804676⟩,
  ⟨3521224,3804631⟩,
  ⟨3521175,3804586⟩,
  ⟨3521126,3804541⟩,
  ⟨3521077,3804496⟩,
  ⟨3521028,3804451⟩,
  ⟨3520978,3804406⟩,
  ⟨3520929,3804361⟩,
  ⟨3520880,3804316⟩
]

theorem screenA294200Block10976_11008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10976 screenA294200Boundary11008 screenA294200Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 10976 screenA294200Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11008_11040 : List CellEndpoint := [
  ⟨3520831,3804271⟩,
  ⟨3520782,3804226⟩,
  ⟨3520733,3804181⟩,
  ⟨3520684,3804136⟩,
  ⟨3520635,3804091⟩,
  ⟨3520586,3804047⟩,
  ⟨3520537,3804002⟩,
  ⟨3520488,3803957⟩,
  ⟨3520438,3803912⟩,
  ⟨3520389,3803867⟩,
  ⟨3520340,3803822⟩,
  ⟨3520291,3803777⟩,
  ⟨3520242,3803732⟩,
  ⟨3520193,3803687⟩,
  ⟨3520144,3803642⟩,
  ⟨3520095,3803597⟩,
  ⟨3520046,3803552⟩,
  ⟨3519997,3803507⟩,
  ⟨3519948,3803462⟩,
  ⟨3519899,3803417⟩,
  ⟨3519850,3803373⟩,
  ⟨3519801,3803328⟩,
  ⟨3519752,3803283⟩,
  ⟨3519703,3803238⟩,
  ⟨3519654,3803193⟩,
  ⟨3519605,3803148⟩,
  ⟨3519556,3803103⟩,
  ⟨3519507,3803058⟩,
  ⟨3519458,3803013⟩,
  ⟨3519409,3802968⟩,
  ⟨3519360,3802924⟩,
  ⟨3519311,3802879⟩
]

theorem screenA294200Block11008_11040 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11008 screenA294200Boundary11040 screenA294200Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11008 screenA294200Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11040_11072 : List CellEndpoint := [
  ⟨3519262,3802834⟩,
  ⟨3519213,3802789⟩,
  ⟨3519164,3802744⟩,
  ⟨3519115,3802699⟩,
  ⟨3519066,3802654⟩,
  ⟨3519017,3802610⟩,
  ⟨3518968,3802565⟩,
  ⟨3518919,3802520⟩,
  ⟨3518870,3802475⟩,
  ⟨3518821,3802430⟩,
  ⟨3518772,3802385⟩,
  ⟨3518723,3802341⟩,
  ⟨3518674,3802296⟩,
  ⟨3518625,3802251⟩,
  ⟨3518576,3802206⟩,
  ⟨3518527,3802161⟩,
  ⟨3518479,3802117⟩,
  ⟨3518430,3802072⟩,
  ⟨3518381,3802027⟩,
  ⟨3518332,3801982⟩,
  ⟨3518283,3801937⟩,
  ⟨3518234,3801893⟩,
  ⟨3518185,3801848⟩,
  ⟨3518136,3801803⟩,
  ⟨3518087,3801758⟩,
  ⟨3518038,3801713⟩,
  ⟨3517990,3801669⟩,
  ⟨3517941,3801624⟩,
  ⟨3517892,3801579⟩,
  ⟨3517843,3801534⟩,
  ⟨3517794,3801490⟩,
  ⟨3517745,3801445⟩
]

theorem screenA294200Block11040_11072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11040 screenA294200Boundary11072 screenA294200Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11040 screenA294200Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11072_11104 : List CellEndpoint := [
  ⟨3517696,3801400⟩,
  ⟨3517647,3801355⟩,
  ⟨3517599,3801311⟩,
  ⟨3517550,3801266⟩,
  ⟨3517501,3801221⟩,
  ⟨3517452,3801176⟩,
  ⟨3517403,3801132⟩,
  ⟨3517354,3801087⟩,
  ⟨3517305,3801042⟩,
  ⟨3517257,3800997⟩,
  ⟨3517208,3800953⟩,
  ⟨3517159,3800908⟩,
  ⟨3517110,3800863⟩,
  ⟨3517061,3800819⟩,
  ⟨3517012,3800774⟩,
  ⟨3516964,3800729⟩,
  ⟨3516915,3800685⟩,
  ⟨3516866,3800640⟩,
  ⟨3516817,3800595⟩,
  ⟨3516768,3800550⟩,
  ⟨3516720,3800506⟩,
  ⟨3516671,3800461⟩,
  ⟨3516622,3800416⟩,
  ⟨3516573,3800372⟩,
  ⟨3516524,3800327⟩,
  ⟨3516476,3800282⟩,
  ⟨3516427,3800238⟩,
  ⟨3516378,3800193⟩,
  ⟨3516329,3800149⟩,
  ⟨3516280,3800104⟩,
  ⟨3516232,3800059⟩,
  ⟨3516183,3800015⟩
]

theorem screenA294200Block11072_11104 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11072 screenA294200Boundary11104 screenA294200Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11072 screenA294200Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11104_11136 : List CellEndpoint := [
  ⟨3516134,3799970⟩,
  ⟨3516085,3799925⟩,
  ⟨3516037,3799881⟩,
  ⟨3515988,3799836⟩,
  ⟨3515939,3799791⟩,
  ⟨3515890,3799747⟩,
  ⟨3515842,3799702⟩,
  ⟨3515793,3799658⟩,
  ⟨3515744,3799613⟩,
  ⟨3515695,3799568⟩,
  ⟨3515647,3799524⟩,
  ⟨3515598,3799479⟩,
  ⟨3515549,3799435⟩,
  ⟨3515501,3799390⟩,
  ⟨3515452,3799345⟩,
  ⟨3515403,3799301⟩,
  ⟨3515354,3799256⟩,
  ⟨3515306,3799212⟩,
  ⟨3515257,3799167⟩,
  ⟨3515208,3799123⟩,
  ⟨3515160,3799078⟩,
  ⟨3515111,3799033⟩,
  ⟨3515062,3798989⟩,
  ⟨3515014,3798944⟩,
  ⟨3514965,3798900⟩,
  ⟨3514916,3798855⟩,
  ⟨3514868,3798811⟩,
  ⟨3514819,3798766⟩,
  ⟨3514770,3798722⟩,
  ⟨3514722,3798677⟩,
  ⟨3514673,3798632⟩,
  ⟨3514624,3798588⟩
]

theorem screenA294200Block11104_11136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11104 screenA294200Boundary11136 screenA294200Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11104 screenA294200Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11136_11168 : List CellEndpoint := [
  ⟨3514576,3798543⟩,
  ⟨3514527,3798499⟩,
  ⟨3514478,3798454⟩,
  ⟨3514430,3798410⟩,
  ⟨3514381,3798365⟩,
  ⟨3514332,3798321⟩,
  ⟨3514284,3798276⟩,
  ⟨3514235,3798232⟩,
  ⟨3514187,3798187⟩,
  ⟨3514138,3798143⟩,
  ⟨3514089,3798098⟩,
  ⟨3514041,3798054⟩,
  ⟨3513992,3798009⟩,
  ⟨3513944,3797965⟩,
  ⟨3513895,3797920⟩,
  ⟨3513846,3797876⟩,
  ⟨3513798,3797832⟩,
  ⟨3513749,3797787⟩,
  ⟨3513701,3797743⟩,
  ⟨3513652,3797698⟩,
  ⟨3513603,3797654⟩,
  ⟨3513555,3797609⟩,
  ⟨3513506,3797565⟩,
  ⟨3513458,3797520⟩,
  ⟨3513409,3797476⟩,
  ⟨3513361,3797431⟩,
  ⟨3513312,3797387⟩,
  ⟨3513263,3797343⟩,
  ⟨3513215,3797298⟩,
  ⟨3513166,3797254⟩,
  ⟨3513118,3797209⟩,
  ⟨3513069,3797165⟩
]

theorem screenA294200Block11136_11168 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11136 screenA294200Boundary11168 screenA294200Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11136 screenA294200Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11168_11200 : List CellEndpoint := [
  ⟨3513021,3797121⟩,
  ⟨3512972,3797076⟩,
  ⟨3512924,3797032⟩,
  ⟨3512875,3796987⟩,
  ⟨3512827,3796943⟩,
  ⟨3512778,3796899⟩,
  ⟨3512730,3796854⟩,
  ⟨3512681,3796810⟩,
  ⟨3512633,3796765⟩,
  ⟨3512584,3796721⟩,
  ⟨3512536,3796677⟩,
  ⟨3512487,3796632⟩,
  ⟨3512439,3796588⟩,
  ⟨3512390,3796544⟩,
  ⟨3512342,3796499⟩,
  ⟨3512293,3796455⟩,
  ⟨3512245,3796410⟩,
  ⟨3512196,3796366⟩,
  ⟨3512148,3796322⟩,
  ⟨3512099,3796277⟩,
  ⟨3512051,3796233⟩,
  ⟨3512002,3796189⟩,
  ⟨3511954,3796144⟩,
  ⟨3511905,3796100⟩,
  ⟨3511857,3796056⟩,
  ⟨3511808,3796011⟩,
  ⟨3511760,3795967⟩,
  ⟨3511712,3795923⟩,
  ⟨3511663,3795878⟩,
  ⟨3511615,3795834⟩,
  ⟨3511566,3795790⟩,
  ⟨3511518,3795746⟩
]

theorem screenA294200Block11168_11200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11168 screenA294200Boundary11200 screenA294200Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11168 screenA294200Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11200_11232 : List CellEndpoint := [
  ⟨3511469,3795701⟩,
  ⟨3511421,3795657⟩,
  ⟨3511373,3795613⟩,
  ⟨3511324,3795568⟩,
  ⟨3511276,3795524⟩,
  ⟨3511227,3795480⟩,
  ⟨3511179,3795436⟩,
  ⟨3511131,3795391⟩,
  ⟨3511082,3795347⟩,
  ⟨3511034,3795303⟩,
  ⟨3510985,3795258⟩,
  ⟨3510937,3795214⟩,
  ⟨3510889,3795170⟩,
  ⟨3510840,3795126⟩,
  ⟨3510792,3795081⟩,
  ⟨3510743,3795037⟩,
  ⟨3510695,3794993⟩,
  ⟨3510647,3794949⟩,
  ⟨3510598,3794904⟩,
  ⟨3510550,3794860⟩,
  ⟨3510502,3794816⟩,
  ⟨3510453,3794772⟩,
  ⟨3510405,3794728⟩,
  ⟨3510356,3794683⟩,
  ⟨3510308,3794639⟩,
  ⟨3510260,3794595⟩,
  ⟨3510211,3794551⟩,
  ⟨3510163,3794506⟩,
  ⟨3510115,3794462⟩,
  ⟨3510066,3794418⟩,
  ⟨3510018,3794374⟩,
  ⟨3509970,3794330⟩
]

theorem screenA294200Block11200_11232 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11200 screenA294200Boundary11232 screenA294200Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11200 screenA294200Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows11232_11264 : List CellEndpoint := [
  ⟨3509921,3794286⟩,
  ⟨3509873,3794241⟩,
  ⟨3509825,3794197⟩,
  ⟨3509777,3794153⟩,
  ⟨3509728,3794109⟩,
  ⟨3509680,3794065⟩,
  ⟨3509632,3794020⟩,
  ⟨3509583,3793976⟩,
  ⟨3509535,3793932⟩,
  ⟨3509487,3793888⟩,
  ⟨3509438,3793844⟩,
  ⟨3509390,3793800⟩,
  ⟨3509342,3793756⟩,
  ⟨3509294,3793711⟩,
  ⟨3509245,3793667⟩,
  ⟨3509197,3793623⟩,
  ⟨3509149,3793579⟩,
  ⟨3509101,3793535⟩,
  ⟨3509052,3793491⟩,
  ⟨3509004,3793447⟩,
  ⟨3508956,3793403⟩,
  ⟨3508908,3793358⟩,
  ⟨3508859,3793314⟩,
  ⟨3508811,3793270⟩,
  ⟨3508763,3793226⟩,
  ⟨3508715,3793182⟩,
  ⟨3508666,3793138⟩,
  ⟨3508618,3793094⟩,
  ⟨3508570,3793050⟩,
  ⟨3508522,3793006⟩,
  ⟨3508473,3792962⟩,
  ⟨3508425,3792917⟩
]

theorem screenA294200Block11232_11264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11232 screenA294200Boundary11264 screenA294200Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 11232 screenA294200Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows10752_10816 : List CellEndpoint := screenA294200Rows10752_10784++screenA294200Rows10784_10816
theorem screenA294200Block10752_10816 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10752 screenA294200Boundary10816 screenA294200Rows10752_10816 :=
  screenA294200Block10752_10784.append screenA294200Block10784_10816

def screenA294200Rows10816_10880 : List CellEndpoint := screenA294200Rows10816_10848++screenA294200Rows10848_10880
theorem screenA294200Block10816_10880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10816 screenA294200Boundary10880 screenA294200Rows10816_10880 :=
  screenA294200Block10816_10848.append screenA294200Block10848_10880

def screenA294200Rows10752_10880 : List CellEndpoint := screenA294200Rows10752_10816++screenA294200Rows10816_10880
theorem screenA294200Block10752_10880 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10752 screenA294200Boundary10880 screenA294200Rows10752_10880 :=
  screenA294200Block10752_10816.append screenA294200Block10816_10880

def screenA294200Rows10880_10944 : List CellEndpoint := screenA294200Rows10880_10912++screenA294200Rows10912_10944
theorem screenA294200Block10880_10944 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10880 screenA294200Boundary10944 screenA294200Rows10880_10944 :=
  screenA294200Block10880_10912.append screenA294200Block10912_10944

def screenA294200Rows10944_11008 : List CellEndpoint := screenA294200Rows10944_10976++screenA294200Rows10976_11008
theorem screenA294200Block10944_11008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10944 screenA294200Boundary11008 screenA294200Rows10944_11008 :=
  screenA294200Block10944_10976.append screenA294200Block10976_11008

def screenA294200Rows10880_11008 : List CellEndpoint := screenA294200Rows10880_10944++screenA294200Rows10944_11008
theorem screenA294200Block10880_11008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10880 screenA294200Boundary11008 screenA294200Rows10880_11008 :=
  screenA294200Block10880_10944.append screenA294200Block10944_11008

def screenA294200Rows10752_11008 : List CellEndpoint := screenA294200Rows10752_10880++screenA294200Rows10880_11008
theorem screenA294200Block10752_11008 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10752 screenA294200Boundary11008 screenA294200Rows10752_11008 :=
  screenA294200Block10752_10880.append screenA294200Block10880_11008

def screenA294200Rows11008_11072 : List CellEndpoint := screenA294200Rows11008_11040++screenA294200Rows11040_11072
theorem screenA294200Block11008_11072 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11008 screenA294200Boundary11072 screenA294200Rows11008_11072 :=
  screenA294200Block11008_11040.append screenA294200Block11040_11072

def screenA294200Rows11072_11136 : List CellEndpoint := screenA294200Rows11072_11104++screenA294200Rows11104_11136
theorem screenA294200Block11072_11136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11072 screenA294200Boundary11136 screenA294200Rows11072_11136 :=
  screenA294200Block11072_11104.append screenA294200Block11104_11136

def screenA294200Rows11008_11136 : List CellEndpoint := screenA294200Rows11008_11072++screenA294200Rows11072_11136
theorem screenA294200Block11008_11136 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11008 screenA294200Boundary11136 screenA294200Rows11008_11136 :=
  screenA294200Block11008_11072.append screenA294200Block11072_11136

def screenA294200Rows11136_11200 : List CellEndpoint := screenA294200Rows11136_11168++screenA294200Rows11168_11200
theorem screenA294200Block11136_11200 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11136 screenA294200Boundary11200 screenA294200Rows11136_11200 :=
  screenA294200Block11136_11168.append screenA294200Block11168_11200

def screenA294200Rows11200_11264 : List CellEndpoint := screenA294200Rows11200_11232++screenA294200Rows11232_11264
theorem screenA294200Block11200_11264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11200 screenA294200Boundary11264 screenA294200Rows11200_11264 :=
  screenA294200Block11200_11232.append screenA294200Block11232_11264

def screenA294200Rows11136_11264 : List CellEndpoint := screenA294200Rows11136_11200++screenA294200Rows11200_11264
theorem screenA294200Block11136_11264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11136 screenA294200Boundary11264 screenA294200Rows11136_11264 :=
  screenA294200Block11136_11200.append screenA294200Block11200_11264

def screenA294200Rows11008_11264 : List CellEndpoint := screenA294200Rows11008_11136++screenA294200Rows11136_11264
theorem screenA294200Block11008_11264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary11008 screenA294200Boundary11264 screenA294200Rows11008_11264 :=
  screenA294200Block11008_11136.append screenA294200Block11136_11264

def screenA294200Rows10752_11264 : List CellEndpoint := screenA294200Rows10752_11008++screenA294200Rows11008_11264
theorem screenA294200Block10752_11264 : GridCertificateBlock screenA294200Parameters screenA294200Boundary10752 screenA294200Boundary11264 screenA294200Rows10752_11264 :=
  screenA294200Block10752_11008.append screenA294200Block11008_11264

end V8.RealModel.ScreenGrid
