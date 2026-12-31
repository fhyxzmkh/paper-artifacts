import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows10752_10784 : List CellEndpoint := [
  ⟨3226262,3533160⟩,
  ⟨3226207,3533111⟩,
  ⟨3226152,3533062⟩,
  ⟨3226097,3533013⟩,
  ⟨3226042,3532964⟩,
  ⟨3225987,3532915⟩,
  ⟨3225932,3532865⟩,
  ⟨3225877,3532816⟩,
  ⟨3225822,3532767⟩,
  ⟨3225767,3532718⟩,
  ⟨3225712,3532669⟩,
  ⟨3225657,3532620⟩,
  ⟨3225602,3532571⟩,
  ⟨3225547,3532521⟩,
  ⟨3225492,3532472⟩,
  ⟨3225437,3532423⟩,
  ⟨3225383,3532374⟩,
  ⟨3225328,3532325⟩,
  ⟨3225273,3532276⟩,
  ⟨3225218,3532227⟩,
  ⟨3225163,3532178⟩,
  ⟨3225108,3532129⟩,
  ⟨3225053,3532080⟩,
  ⟨3224998,3532030⟩,
  ⟨3224943,3531981⟩,
  ⟨3224888,3531932⟩,
  ⟨3224834,3531883⟩,
  ⟨3224779,3531834⟩,
  ⟨3224724,3531785⟩,
  ⟨3224669,3531736⟩,
  ⟨3224614,3531687⟩,
  ⟨3224559,3531638⟩
]

theorem screenA102700Block10752_10784 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10752 screenA102700Boundary10784 screenA102700Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10752 screenA102700Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10784_10816 : List CellEndpoint := [
  ⟨3224504,3531589⟩,
  ⟨3224449,3531540⟩,
  ⟨3224395,3531491⟩,
  ⟨3224340,3531442⟩,
  ⟨3224285,3531393⟩,
  ⟨3224230,3531344⟩,
  ⟨3224175,3531295⟩,
  ⟨3224120,3531246⟩,
  ⟨3224065,3531197⟩,
  ⟨3224011,3531148⟩,
  ⟨3223956,3531099⟩,
  ⟨3223901,3531050⟩,
  ⟨3223846,3531001⟩,
  ⟨3223791,3530952⟩,
  ⟨3223737,3530903⟩,
  ⟨3223682,3530854⟩,
  ⟨3223627,3530805⟩,
  ⟨3223572,3530756⟩,
  ⟨3223517,3530707⟩,
  ⟨3223463,3530658⟩,
  ⟨3223408,3530609⟩,
  ⟨3223353,3530560⟩,
  ⟨3223298,3530511⟩,
  ⟨3223243,3530462⟩,
  ⟨3223189,3530413⟩,
  ⟨3223134,3530364⟩,
  ⟨3223079,3530315⟩,
  ⟨3223024,3530266⟩,
  ⟨3222970,3530217⟩,
  ⟨3222915,3530168⟩,
  ⟨3222860,3530119⟩,
  ⟨3222805,3530070⟩
]

theorem screenA102700Block10784_10816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10784 screenA102700Boundary10816 screenA102700Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10784 screenA102700Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10816_10848 : List CellEndpoint := [
  ⟨3222751,3530021⟩,
  ⟨3222696,3529972⟩,
  ⟨3222641,3529924⟩,
  ⟨3222586,3529875⟩,
  ⟨3222532,3529826⟩,
  ⟨3222477,3529777⟩,
  ⟨3222422,3529728⟩,
  ⟨3222368,3529679⟩,
  ⟨3222313,3529630⟩,
  ⟨3222258,3529581⟩,
  ⟨3222203,3529532⟩,
  ⟨3222149,3529483⟩,
  ⟨3222094,3529435⟩,
  ⟨3222039,3529386⟩,
  ⟨3221985,3529337⟩,
  ⟨3221930,3529288⟩,
  ⟨3221875,3529239⟩,
  ⟨3221821,3529190⟩,
  ⟨3221766,3529141⟩,
  ⟨3221711,3529093⟩,
  ⟨3221657,3529044⟩,
  ⟨3221602,3528995⟩,
  ⟨3221547,3528946⟩,
  ⟨3221493,3528897⟩,
  ⟨3221438,3528848⟩,
  ⟨3221383,3528800⟩,
  ⟨3221329,3528751⟩,
  ⟨3221274,3528702⟩,
  ⟨3221219,3528653⟩,
  ⟨3221165,3528604⟩,
  ⟨3221110,3528555⟩,
  ⟨3221056,3528507⟩
]

theorem screenA102700Block10816_10848 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10816 screenA102700Boundary10848 screenA102700Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10816 screenA102700Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10848_10880 : List CellEndpoint := [
  ⟨3221001,3528458⟩,
  ⟨3220946,3528409⟩,
  ⟨3220892,3528360⟩,
  ⟨3220837,3528311⟩,
  ⟨3220783,3528263⟩,
  ⟨3220728,3528214⟩,
  ⟨3220673,3528165⟩,
  ⟨3220619,3528116⟩,
  ⟨3220564,3528068⟩,
  ⟨3220510,3528019⟩,
  ⟨3220455,3527970⟩,
  ⟨3220400,3527921⟩,
  ⟨3220346,3527873⟩,
  ⟨3220291,3527824⟩,
  ⟨3220237,3527775⟩,
  ⟨3220182,3527726⟩,
  ⟨3220128,3527678⟩,
  ⟨3220073,3527629⟩,
  ⟨3220018,3527580⟩,
  ⟨3219964,3527531⟩,
  ⟨3219909,3527483⟩,
  ⟨3219855,3527434⟩,
  ⟨3219800,3527385⟩,
  ⟨3219746,3527337⟩,
  ⟨3219691,3527288⟩,
  ⟨3219637,3527239⟩,
  ⟨3219582,3527190⟩,
  ⟨3219528,3527142⟩,
  ⟨3219473,3527093⟩,
  ⟨3219419,3527044⟩,
  ⟨3219364,3526996⟩,
  ⟨3219310,3526947⟩
]

theorem screenA102700Block10848_10880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10848 screenA102700Boundary10880 screenA102700Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10848 screenA102700Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10880_10912 : List CellEndpoint := [
  ⟨3219255,3526898⟩,
  ⟨3219201,3526850⟩,
  ⟨3219146,3526801⟩,
  ⟨3219092,3526752⟩,
  ⟨3219037,3526704⟩,
  ⟨3218983,3526655⟩,
  ⟨3218928,3526606⟩,
  ⟨3218874,3526558⟩,
  ⟨3218819,3526509⟩,
  ⟨3218765,3526460⟩,
  ⟨3218710,3526412⟩,
  ⟨3218656,3526363⟩,
  ⟨3218602,3526315⟩,
  ⟨3218547,3526266⟩,
  ⟨3218493,3526217⟩,
  ⟨3218438,3526169⟩,
  ⟨3218384,3526120⟩,
  ⟨3218329,3526071⟩,
  ⟨3218275,3526023⟩,
  ⟨3218220,3525974⟩,
  ⟨3218166,3525926⟩,
  ⟨3218112,3525877⟩,
  ⟨3218057,3525829⟩,
  ⟨3218003,3525780⟩,
  ⟨3217948,3525731⟩,
  ⟨3217894,3525683⟩,
  ⟨3217840,3525634⟩,
  ⟨3217785,3525586⟩,
  ⟨3217731,3525537⟩,
  ⟨3217676,3525488⟩,
  ⟨3217622,3525440⟩,
  ⟨3217568,3525391⟩
]

theorem screenA102700Block10880_10912 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10880 screenA102700Boundary10912 screenA102700Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10880 screenA102700Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10912_10944 : List CellEndpoint := [
  ⟨3217513,3525343⟩,
  ⟨3217459,3525294⟩,
  ⟨3217405,3525246⟩,
  ⟨3217350,3525197⟩,
  ⟨3217296,3525149⟩,
  ⟨3217241,3525100⟩,
  ⟨3217187,3525052⟩,
  ⟨3217133,3525003⟩,
  ⟨3217078,3524955⟩,
  ⟨3217024,3524906⟩,
  ⟨3216970,3524858⟩,
  ⟨3216915,3524809⟩,
  ⟨3216861,3524761⟩,
  ⟨3216807,3524712⟩,
  ⟨3216752,3524664⟩,
  ⟨3216698,3524615⟩,
  ⟨3216644,3524567⟩,
  ⟨3216589,3524518⟩,
  ⟨3216535,3524470⟩,
  ⟨3216481,3524421⟩,
  ⟨3216426,3524373⟩,
  ⟨3216372,3524324⟩,
  ⟨3216318,3524276⟩,
  ⟨3216264,3524227⟩,
  ⟨3216209,3524179⟩,
  ⟨3216155,3524130⟩,
  ⟨3216101,3524082⟩,
  ⟨3216046,3524033⟩,
  ⟨3215992,3523985⟩,
  ⟨3215938,3523937⟩,
  ⟨3215884,3523888⟩,
  ⟨3215829,3523840⟩
]

theorem screenA102700Block10912_10944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10912 screenA102700Boundary10944 screenA102700Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10912 screenA102700Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10944_10976 : List CellEndpoint := [
  ⟨3215775,3523791⟩,
  ⟨3215721,3523743⟩,
  ⟨3215667,3523694⟩,
  ⟨3215612,3523646⟩,
  ⟨3215558,3523598⟩,
  ⟨3215504,3523549⟩,
  ⟨3215450,3523501⟩,
  ⟨3215395,3523452⟩,
  ⟨3215341,3523404⟩,
  ⟨3215287,3523356⟩,
  ⟨3215233,3523307⟩,
  ⟨3215178,3523259⟩,
  ⟨3215124,3523210⟩,
  ⟨3215070,3523162⟩,
  ⟨3215016,3523114⟩,
  ⟨3214962,3523065⟩,
  ⟨3214907,3523017⟩,
  ⟨3214853,3522969⟩,
  ⟨3214799,3522920⟩,
  ⟨3214745,3522872⟩,
  ⟨3214691,3522824⟩,
  ⟨3214636,3522775⟩,
  ⟨3214582,3522727⟩,
  ⟨3214528,3522678⟩,
  ⟨3214474,3522630⟩,
  ⟨3214420,3522582⟩,
  ⟨3214366,3522533⟩,
  ⟨3214311,3522485⟩,
  ⟨3214257,3522437⟩,
  ⟨3214203,3522389⟩,
  ⟨3214149,3522340⟩,
  ⟨3214095,3522292⟩
]

theorem screenA102700Block10944_10976 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10944 screenA102700Boundary10976 screenA102700Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10944 screenA102700Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10976_11008 : List CellEndpoint := [
  ⟨3214041,3522244⟩,
  ⟨3213987,3522195⟩,
  ⟨3213932,3522147⟩,
  ⟨3213878,3522099⟩,
  ⟨3213824,3522050⟩,
  ⟨3213770,3522002⟩,
  ⟨3213716,3521954⟩,
  ⟨3213662,3521906⟩,
  ⟨3213608,3521857⟩,
  ⟨3213554,3521809⟩,
  ⟨3213500,3521761⟩,
  ⟨3213445,3521713⟩,
  ⟨3213391,3521664⟩,
  ⟨3213337,3521616⟩,
  ⟨3213283,3521568⟩,
  ⟨3213229,3521519⟩,
  ⟨3213175,3521471⟩,
  ⟨3213121,3521423⟩,
  ⟨3213067,3521375⟩,
  ⟨3213013,3521327⟩,
  ⟨3212959,3521278⟩,
  ⟨3212905,3521230⟩,
  ⟨3212851,3521182⟩,
  ⟨3212797,3521134⟩,
  ⟨3212743,3521085⟩,
  ⟨3212689,3521037⟩,
  ⟨3212635,3520989⟩,
  ⟨3212580,3520941⟩,
  ⟨3212526,3520893⟩,
  ⟨3212472,3520844⟩,
  ⟨3212418,3520796⟩,
  ⟨3212364,3520748⟩
]

theorem screenA102700Block10976_11008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10976 screenA102700Boundary11008 screenA102700Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 10976 screenA102700Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11008_11040 : List CellEndpoint := [
  ⟨3212310,3520700⟩,
  ⟨3212256,3520652⟩,
  ⟨3212202,3520604⟩,
  ⟨3212148,3520555⟩,
  ⟨3212094,3520507⟩,
  ⟨3212040,3520459⟩,
  ⟨3211986,3520411⟩,
  ⟨3211932,3520363⟩,
  ⟨3211878,3520315⟩,
  ⟨3211824,3520266⟩,
  ⟨3211770,3520218⟩,
  ⟨3211716,3520170⟩,
  ⟨3211662,3520122⟩,
  ⟨3211609,3520074⟩,
  ⟨3211555,3520026⟩,
  ⟨3211501,3519978⟩,
  ⟨3211447,3519929⟩,
  ⟨3211393,3519881⟩,
  ⟨3211339,3519833⟩,
  ⟨3211285,3519785⟩,
  ⟨3211231,3519737⟩,
  ⟨3211177,3519689⟩,
  ⟨3211123,3519641⟩,
  ⟨3211069,3519593⟩,
  ⟨3211015,3519545⟩,
  ⟨3210961,3519497⟩,
  ⟨3210907,3519448⟩,
  ⟨3210853,3519400⟩,
  ⟨3210799,3519352⟩,
  ⟨3210745,3519304⟩,
  ⟨3210691,3519256⟩,
  ⟨3210638,3519208⟩
]

theorem screenA102700Block11008_11040 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11008 screenA102700Boundary11040 screenA102700Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11008 screenA102700Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11040_11072 : List CellEndpoint := [
  ⟨3210584,3519160⟩,
  ⟨3210530,3519112⟩,
  ⟨3210476,3519064⟩,
  ⟨3210422,3519016⟩,
  ⟨3210368,3518968⟩,
  ⟨3210314,3518920⟩,
  ⟨3210260,3518872⟩,
  ⟨3210206,3518824⟩,
  ⟨3210152,3518776⟩,
  ⟨3210099,3518728⟩,
  ⟨3210045,3518680⟩,
  ⟨3209991,3518632⟩,
  ⟨3209937,3518584⟩,
  ⟨3209883,3518536⟩,
  ⟨3209829,3518488⟩,
  ⟨3209775,3518440⟩,
  ⟨3209722,3518392⟩,
  ⟨3209668,3518344⟩,
  ⟨3209614,3518296⟩,
  ⟨3209560,3518248⟩,
  ⟨3209506,3518200⟩,
  ⟨3209452,3518152⟩,
  ⟨3209399,3518104⟩,
  ⟨3209345,3518056⟩,
  ⟨3209291,3518008⟩,
  ⟨3209237,3517960⟩,
  ⟨3209183,3517912⟩,
  ⟨3209129,3517864⟩,
  ⟨3209076,3517816⟩,
  ⟨3209022,3517768⟩,
  ⟨3208968,3517720⟩,
  ⟨3208914,3517672⟩
]

theorem screenA102700Block11040_11072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11040 screenA102700Boundary11072 screenA102700Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11040 screenA102700Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11072_11104 : List CellEndpoint := [
  ⟨3208860,3517624⟩,
  ⟨3208807,3517576⟩,
  ⟨3208753,3517528⟩,
  ⟨3208699,3517480⟩,
  ⟨3208645,3517432⟩,
  ⟨3208592,3517384⟩,
  ⟨3208538,3517336⟩,
  ⟨3208484,3517289⟩,
  ⟨3208430,3517241⟩,
  ⟨3208377,3517193⟩,
  ⟨3208323,3517145⟩,
  ⟨3208269,3517097⟩,
  ⟨3208215,3517049⟩,
  ⟨3208162,3517001⟩,
  ⟨3208108,3516953⟩,
  ⟨3208054,3516905⟩,
  ⟨3208000,3516857⟩,
  ⟨3207947,3516810⟩,
  ⟨3207893,3516762⟩,
  ⟨3207839,3516714⟩,
  ⟨3207785,3516666⟩,
  ⟨3207732,3516618⟩,
  ⟨3207678,3516570⟩,
  ⟨3207624,3516522⟩,
  ⟨3207571,3516475⟩,
  ⟨3207517,3516427⟩,
  ⟨3207463,3516379⟩,
  ⟨3207410,3516331⟩,
  ⟨3207356,3516283⟩,
  ⟨3207302,3516235⟩,
  ⟨3207249,3516188⟩,
  ⟨3207195,3516140⟩
]

theorem screenA102700Block11072_11104 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11072 screenA102700Boundary11104 screenA102700Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11072 screenA102700Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11104_11136 : List CellEndpoint := [
  ⟨3207141,3516092⟩,
  ⟨3207088,3516044⟩,
  ⟨3207034,3515996⟩,
  ⟨3206980,3515948⟩,
  ⟨3206927,3515901⟩,
  ⟨3206873,3515853⟩,
  ⟨3206819,3515805⟩,
  ⟨3206766,3515757⟩,
  ⟨3206712,3515709⟩,
  ⟨3206658,3515662⟩,
  ⟨3206605,3515614⟩,
  ⟨3206551,3515566⟩,
  ⟨3206498,3515518⟩,
  ⟨3206444,3515471⟩,
  ⟨3206390,3515423⟩,
  ⟨3206337,3515375⟩,
  ⟨3206283,3515327⟩,
  ⟨3206230,3515280⟩,
  ⟨3206176,3515232⟩,
  ⟨3206122,3515184⟩,
  ⟨3206069,3515136⟩,
  ⟨3206015,3515089⟩,
  ⟨3205962,3515041⟩,
  ⟨3205908,3514993⟩,
  ⟨3205854,3514945⟩,
  ⟨3205801,3514898⟩,
  ⟨3205747,3514850⟩,
  ⟨3205694,3514802⟩,
  ⟨3205640,3514754⟩,
  ⟨3205586,3514707⟩,
  ⟨3205533,3514659⟩,
  ⟨3205479,3514611⟩
]

theorem screenA102700Block11104_11136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11104 screenA102700Boundary11136 screenA102700Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11104 screenA102700Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11136_11168 : List CellEndpoint := [
  ⟨3205426,3514564⟩,
  ⟨3205372,3514516⟩,
  ⟨3205319,3514468⟩,
  ⟨3205265,3514421⟩,
  ⟨3205212,3514373⟩,
  ⟨3205158,3514325⟩,
  ⟨3205105,3514277⟩,
  ⟨3205051,3514230⟩,
  ⟨3204997,3514182⟩,
  ⟨3204944,3514134⟩,
  ⟨3204890,3514087⟩,
  ⟨3204837,3514039⟩,
  ⟨3204783,3513991⟩,
  ⟨3204730,3513944⟩,
  ⟨3204676,3513896⟩,
  ⟨3204623,3513849⟩,
  ⟨3204569,3513801⟩,
  ⟨3204516,3513753⟩,
  ⟨3204462,3513706⟩,
  ⟨3204409,3513658⟩,
  ⟨3204355,3513610⟩,
  ⟨3204302,3513563⟩,
  ⟨3204248,3513515⟩,
  ⟨3204195,3513467⟩,
  ⟨3204142,3513420⟩,
  ⟨3204088,3513372⟩,
  ⟨3204035,3513325⟩,
  ⟨3203981,3513277⟩,
  ⟨3203928,3513229⟩,
  ⟨3203874,3513182⟩,
  ⟨3203821,3513134⟩,
  ⟨3203767,3513087⟩
]

theorem screenA102700Block11136_11168 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11136 screenA102700Boundary11168 screenA102700Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11136 screenA102700Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11168_11200 : List CellEndpoint := [
  ⟨3203714,3513039⟩,
  ⟨3203660,3512991⟩,
  ⟨3203607,3512944⟩,
  ⟨3203554,3512896⟩,
  ⟨3203500,3512849⟩,
  ⟨3203447,3512801⟩,
  ⟨3203393,3512754⟩,
  ⟨3203340,3512706⟩,
  ⟨3203286,3512659⟩,
  ⟨3203233,3512611⟩,
  ⟨3203180,3512563⟩,
  ⟨3203126,3512516⟩,
  ⟨3203073,3512468⟩,
  ⟨3203019,3512421⟩,
  ⟨3202966,3512373⟩,
  ⟨3202913,3512326⟩,
  ⟨3202859,3512278⟩,
  ⟨3202806,3512231⟩,
  ⟨3202753,3512183⟩,
  ⟨3202699,3512136⟩,
  ⟨3202646,3512088⟩,
  ⟨3202592,3512041⟩,
  ⟨3202539,3511993⟩,
  ⟨3202486,3511946⟩,
  ⟨3202432,3511898⟩,
  ⟨3202379,3511851⟩,
  ⟨3202326,3511803⟩,
  ⟨3202272,3511756⟩,
  ⟨3202219,3511708⟩,
  ⟨3202166,3511661⟩,
  ⟨3202112,3511613⟩,
  ⟨3202059,3511566⟩
]

theorem screenA102700Block11168_11200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11168 screenA102700Boundary11200 screenA102700Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11168 screenA102700Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11200_11232 : List CellEndpoint := [
  ⟨3202006,3511518⟩,
  ⟨3201952,3511471⟩,
  ⟨3201899,3511423⟩,
  ⟨3201846,3511376⟩,
  ⟨3201792,3511329⟩,
  ⟨3201739,3511281⟩,
  ⟨3201686,3511234⟩,
  ⟨3201632,3511186⟩,
  ⟨3201579,3511139⟩,
  ⟨3201526,3511091⟩,
  ⟨3201473,3511044⟩,
  ⟨3201419,3510996⟩,
  ⟨3201366,3510949⟩,
  ⟨3201313,3510902⟩,
  ⟨3201259,3510854⟩,
  ⟨3201206,3510807⟩,
  ⟨3201153,3510759⟩,
  ⟨3201100,3510712⟩,
  ⟨3201046,3510665⟩,
  ⟨3200993,3510617⟩,
  ⟨3200940,3510570⟩,
  ⟨3200887,3510522⟩,
  ⟨3200833,3510475⟩,
  ⟨3200780,3510428⟩,
  ⟨3200727,3510380⟩,
  ⟨3200674,3510333⟩,
  ⟨3200620,3510286⟩,
  ⟨3200567,3510238⟩,
  ⟨3200514,3510191⟩,
  ⟨3200461,3510143⟩,
  ⟨3200408,3510096⟩,
  ⟨3200354,3510049⟩
]

theorem screenA102700Block11200_11232 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11200 screenA102700Boundary11232 screenA102700Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11200 screenA102700Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows11232_11264 : List CellEndpoint := [
  ⟨3200301,3510001⟩,
  ⟨3200248,3509954⟩,
  ⟨3200195,3509907⟩,
  ⟨3200141,3509859⟩,
  ⟨3200088,3509812⟩,
  ⟨3200035,3509765⟩,
  ⟨3199982,3509717⟩,
  ⟨3199929,3509670⟩,
  ⟨3199875,3509623⟩,
  ⟨3199822,3509575⟩,
  ⟨3199769,3509528⟩,
  ⟨3199716,3509481⟩,
  ⟨3199663,3509433⟩,
  ⟨3199610,3509386⟩,
  ⟨3199556,3509339⟩,
  ⟨3199503,3509292⟩,
  ⟨3199450,3509244⟩,
  ⟨3199397,3509197⟩,
  ⟨3199344,3509150⟩,
  ⟨3199291,3509102⟩,
  ⟨3199238,3509055⟩,
  ⟨3199184,3509008⟩,
  ⟨3199131,3508961⟩,
  ⟨3199078,3508913⟩,
  ⟨3199025,3508866⟩,
  ⟨3198972,3508819⟩,
  ⟨3198919,3508772⟩,
  ⟨3198866,3508724⟩,
  ⟨3198813,3508677⟩,
  ⟨3198759,3508630⟩,
  ⟨3198706,3508583⟩,
  ⟨3198653,3508535⟩
]

theorem screenA102700Block11232_11264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11232 screenA102700Boundary11264 screenA102700Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 11232 screenA102700Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows10752_10816 : List CellEndpoint := screenA102700Rows10752_10784++screenA102700Rows10784_10816
theorem screenA102700Block10752_10816 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10752 screenA102700Boundary10816 screenA102700Rows10752_10816 :=
  screenA102700Block10752_10784.append screenA102700Block10784_10816

def screenA102700Rows10816_10880 : List CellEndpoint := screenA102700Rows10816_10848++screenA102700Rows10848_10880
theorem screenA102700Block10816_10880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10816 screenA102700Boundary10880 screenA102700Rows10816_10880 :=
  screenA102700Block10816_10848.append screenA102700Block10848_10880

def screenA102700Rows10752_10880 : List CellEndpoint := screenA102700Rows10752_10816++screenA102700Rows10816_10880
theorem screenA102700Block10752_10880 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10752 screenA102700Boundary10880 screenA102700Rows10752_10880 :=
  screenA102700Block10752_10816.append screenA102700Block10816_10880

def screenA102700Rows10880_10944 : List CellEndpoint := screenA102700Rows10880_10912++screenA102700Rows10912_10944
theorem screenA102700Block10880_10944 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10880 screenA102700Boundary10944 screenA102700Rows10880_10944 :=
  screenA102700Block10880_10912.append screenA102700Block10912_10944

def screenA102700Rows10944_11008 : List CellEndpoint := screenA102700Rows10944_10976++screenA102700Rows10976_11008
theorem screenA102700Block10944_11008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10944 screenA102700Boundary11008 screenA102700Rows10944_11008 :=
  screenA102700Block10944_10976.append screenA102700Block10976_11008

def screenA102700Rows10880_11008 : List CellEndpoint := screenA102700Rows10880_10944++screenA102700Rows10944_11008
theorem screenA102700Block10880_11008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10880 screenA102700Boundary11008 screenA102700Rows10880_11008 :=
  screenA102700Block10880_10944.append screenA102700Block10944_11008

def screenA102700Rows10752_11008 : List CellEndpoint := screenA102700Rows10752_10880++screenA102700Rows10880_11008
theorem screenA102700Block10752_11008 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10752 screenA102700Boundary11008 screenA102700Rows10752_11008 :=
  screenA102700Block10752_10880.append screenA102700Block10880_11008

def screenA102700Rows11008_11072 : List CellEndpoint := screenA102700Rows11008_11040++screenA102700Rows11040_11072
theorem screenA102700Block11008_11072 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11008 screenA102700Boundary11072 screenA102700Rows11008_11072 :=
  screenA102700Block11008_11040.append screenA102700Block11040_11072

def screenA102700Rows11072_11136 : List CellEndpoint := screenA102700Rows11072_11104++screenA102700Rows11104_11136
theorem screenA102700Block11072_11136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11072 screenA102700Boundary11136 screenA102700Rows11072_11136 :=
  screenA102700Block11072_11104.append screenA102700Block11104_11136

def screenA102700Rows11008_11136 : List CellEndpoint := screenA102700Rows11008_11072++screenA102700Rows11072_11136
theorem screenA102700Block11008_11136 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11008 screenA102700Boundary11136 screenA102700Rows11008_11136 :=
  screenA102700Block11008_11072.append screenA102700Block11072_11136

def screenA102700Rows11136_11200 : List CellEndpoint := screenA102700Rows11136_11168++screenA102700Rows11168_11200
theorem screenA102700Block11136_11200 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11136 screenA102700Boundary11200 screenA102700Rows11136_11200 :=
  screenA102700Block11136_11168.append screenA102700Block11168_11200

def screenA102700Rows11200_11264 : List CellEndpoint := screenA102700Rows11200_11232++screenA102700Rows11232_11264
theorem screenA102700Block11200_11264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11200 screenA102700Boundary11264 screenA102700Rows11200_11264 :=
  screenA102700Block11200_11232.append screenA102700Block11232_11264

def screenA102700Rows11136_11264 : List CellEndpoint := screenA102700Rows11136_11200++screenA102700Rows11200_11264
theorem screenA102700Block11136_11264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11136 screenA102700Boundary11264 screenA102700Rows11136_11264 :=
  screenA102700Block11136_11200.append screenA102700Block11200_11264

def screenA102700Rows11008_11264 : List CellEndpoint := screenA102700Rows11008_11136++screenA102700Rows11136_11264
theorem screenA102700Block11008_11264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary11008 screenA102700Boundary11264 screenA102700Rows11008_11264 :=
  screenA102700Block11008_11136.append screenA102700Block11136_11264

def screenA102700Rows10752_11264 : List CellEndpoint := screenA102700Rows10752_11008++screenA102700Rows11008_11264
theorem screenA102700Block10752_11264 : GridCertificateBlock screenA102700Parameters screenA102700Boundary10752 screenA102700Boundary11264 screenA102700Rows10752_11264 :=
  screenA102700Block10752_11008.append screenA102700Block11008_11264

end V8.RealModel.ScreenGrid
