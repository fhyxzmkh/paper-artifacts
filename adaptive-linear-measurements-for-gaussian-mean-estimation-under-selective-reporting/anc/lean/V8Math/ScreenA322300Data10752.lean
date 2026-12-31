import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows10752_10784 : List CellEndpoint := [
  ⟨3560253,3841305⟩,
  ⟨3560203,3841260⟩,
  ⟨3560153,3841214⟩,
  ⟨3560103,3841168⟩,
  ⟨3560053,3841123⟩,
  ⟨3560003,3841077⟩,
  ⟨3559954,3841031⟩,
  ⟨3559904,3840986⟩,
  ⟨3559854,3840940⟩,
  ⟨3559804,3840895⟩,
  ⟨3559754,3840849⟩,
  ⟨3559705,3840803⟩,
  ⟨3559655,3840758⟩,
  ⟨3559605,3840712⟩,
  ⟨3559555,3840667⟩,
  ⟨3559505,3840621⟩,
  ⟨3559456,3840575⟩,
  ⟨3559406,3840530⟩,
  ⟨3559356,3840484⟩,
  ⟨3559306,3840439⟩,
  ⟨3559257,3840393⟩,
  ⟨3559207,3840347⟩,
  ⟨3559157,3840302⟩,
  ⟨3559107,3840256⟩,
  ⟨3559057,3840211⟩,
  ⟨3559008,3840165⟩,
  ⟨3558958,3840120⟩,
  ⟨3558908,3840074⟩,
  ⟨3558859,3840029⟩,
  ⟨3558809,3839983⟩,
  ⟨3558759,3839937⟩,
  ⟨3558709,3839892⟩
]

theorem screenA322300Block10752_10784 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10752 screenA322300Boundary10784 screenA322300Rows10752_10784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10752 screenA322300Rows10752_10784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10784_10816 : List CellEndpoint := [
  ⟨3558660,3839846⟩,
  ⟨3558610,3839801⟩,
  ⟨3558560,3839755⟩,
  ⟨3558510,3839710⟩,
  ⟨3558461,3839664⟩,
  ⟨3558411,3839619⟩,
  ⟨3558361,3839573⟩,
  ⟨3558312,3839528⟩,
  ⟨3558262,3839482⟩,
  ⟨3558212,3839437⟩,
  ⟨3558163,3839391⟩,
  ⟨3558113,3839346⟩,
  ⟨3558063,3839300⟩,
  ⟨3558014,3839255⟩,
  ⟨3557964,3839209⟩,
  ⟨3557914,3839164⟩,
  ⟨3557865,3839118⟩,
  ⟨3557815,3839073⟩,
  ⟨3557765,3839027⟩,
  ⟨3557716,3838982⟩,
  ⟨3557666,3838937⟩,
  ⟨3557616,3838891⟩,
  ⟨3557567,3838846⟩,
  ⟨3557517,3838800⟩,
  ⟨3557467,3838755⟩,
  ⟨3557418,3838709⟩,
  ⟨3557368,3838664⟩,
  ⟨3557319,3838618⟩,
  ⟨3557269,3838573⟩,
  ⟨3557219,3838528⟩,
  ⟨3557170,3838482⟩,
  ⟨3557120,3838437⟩
]

theorem screenA322300Block10784_10816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10784 screenA322300Boundary10816 screenA322300Rows10784_10816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10784 screenA322300Rows10784_10816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10816_10848 : List CellEndpoint := [
  ⟨3557071,3838391⟩,
  ⟨3557021,3838346⟩,
  ⟨3556971,3838300⟩,
  ⟨3556922,3838255⟩,
  ⟨3556872,3838210⟩,
  ⟨3556823,3838164⟩,
  ⟨3556773,3838119⟩,
  ⟨3556723,3838073⟩,
  ⟨3556674,3838028⟩,
  ⟨3556624,3837983⟩,
  ⟨3556575,3837937⟩,
  ⟨3556525,3837892⟩,
  ⟨3556476,3837847⟩,
  ⟨3556426,3837801⟩,
  ⟨3556377,3837756⟩,
  ⟨3556327,3837711⟩,
  ⟨3556277,3837665⟩,
  ⟨3556228,3837620⟩,
  ⟨3556178,3837574⟩,
  ⟨3556129,3837529⟩,
  ⟨3556079,3837484⟩,
  ⟨3556030,3837438⟩,
  ⟨3555980,3837393⟩,
  ⟨3555931,3837348⟩,
  ⟨3555881,3837302⟩,
  ⟨3555832,3837257⟩,
  ⟨3555782,3837212⟩,
  ⟨3555733,3837166⟩,
  ⟨3555683,3837121⟩,
  ⟨3555634,3837076⟩,
  ⟨3555584,3837031⟩,
  ⟨3555535,3836985⟩
]

theorem screenA322300Block10816_10848 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10816 screenA322300Boundary10848 screenA322300Rows10816_10848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10816 screenA322300Rows10816_10848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10848_10880 : List CellEndpoint := [
  ⟨3555485,3836940⟩,
  ⟨3555436,3836895⟩,
  ⟨3555386,3836849⟩,
  ⟨3555337,3836804⟩,
  ⟨3555287,3836759⟩,
  ⟨3555238,3836714⟩,
  ⟨3555188,3836668⟩,
  ⟨3555139,3836623⟩,
  ⟨3555090,3836578⟩,
  ⟨3555040,3836532⟩,
  ⟨3554991,3836487⟩,
  ⟨3554941,3836442⟩,
  ⟨3554892,3836397⟩,
  ⟨3554842,3836351⟩,
  ⟨3554793,3836306⟩,
  ⟨3554743,3836261⟩,
  ⟨3554694,3836216⟩,
  ⟨3554645,3836170⟩,
  ⟨3554595,3836125⟩,
  ⟨3554546,3836080⟩,
  ⟨3554496,3836035⟩,
  ⟨3554447,3835990⟩,
  ⟨3554398,3835944⟩,
  ⟨3554348,3835899⟩,
  ⟨3554299,3835854⟩,
  ⟨3554249,3835809⟩,
  ⟨3554200,3835764⟩,
  ⟨3554151,3835718⟩,
  ⟨3554101,3835673⟩,
  ⟨3554052,3835628⟩,
  ⟨3554002,3835583⟩,
  ⟨3553953,3835538⟩
]

theorem screenA322300Block10848_10880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10848 screenA322300Boundary10880 screenA322300Rows10848_10880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10848 screenA322300Rows10848_10880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10880_10912 : List CellEndpoint := [
  ⟨3553904,3835492⟩,
  ⟨3553854,3835447⟩,
  ⟨3553805,3835402⟩,
  ⟨3553756,3835357⟩,
  ⟨3553706,3835312⟩,
  ⟨3553657,3835267⟩,
  ⟨3553607,3835221⟩,
  ⟨3553558,3835176⟩,
  ⟨3553509,3835131⟩,
  ⟨3553459,3835086⟩,
  ⟨3553410,3835041⟩,
  ⟨3553361,3834996⟩,
  ⟨3553311,3834951⟩,
  ⟨3553262,3834905⟩,
  ⟨3553213,3834860⟩,
  ⟨3553163,3834815⟩,
  ⟨3553114,3834770⟩,
  ⟨3553065,3834725⟩,
  ⟨3553015,3834680⟩,
  ⟨3552966,3834635⟩,
  ⟨3552917,3834590⟩,
  ⟨3552868,3834545⟩,
  ⟨3552818,3834499⟩,
  ⟨3552769,3834454⟩,
  ⟨3552720,3834409⟩,
  ⟨3552670,3834364⟩,
  ⟨3552621,3834319⟩,
  ⟨3552572,3834274⟩,
  ⟨3552523,3834229⟩,
  ⟨3552473,3834184⟩,
  ⟨3552424,3834139⟩,
  ⟨3552375,3834094⟩
]

theorem screenA322300Block10880_10912 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10880 screenA322300Boundary10912 screenA322300Rows10880_10912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10880 screenA322300Rows10880_10912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10912_10944 : List CellEndpoint := [
  ⟨3552326,3834049⟩,
  ⟨3552276,3834004⟩,
  ⟨3552227,3833959⟩,
  ⟨3552178,3833914⟩,
  ⟨3552129,3833868⟩,
  ⟨3552079,3833823⟩,
  ⟨3552030,3833778⟩,
  ⟨3551981,3833733⟩,
  ⟨3551932,3833688⟩,
  ⟨3551882,3833643⟩,
  ⟨3551833,3833598⟩,
  ⟨3551784,3833553⟩,
  ⟨3551735,3833508⟩,
  ⟨3551686,3833463⟩,
  ⟨3551636,3833418⟩,
  ⟨3551587,3833373⟩,
  ⟨3551538,3833328⟩,
  ⟨3551489,3833283⟩,
  ⟨3551440,3833238⟩,
  ⟨3551390,3833193⟩,
  ⟨3551341,3833148⟩,
  ⟨3551292,3833103⟩,
  ⟨3551243,3833058⟩,
  ⟨3551194,3833013⟩,
  ⟨3551145,3832968⟩,
  ⟨3551095,3832923⟩,
  ⟨3551046,3832878⟩,
  ⟨3550997,3832833⟩,
  ⟨3550948,3832788⟩,
  ⟨3550899,3832743⟩,
  ⟨3550850,3832699⟩,
  ⟨3550800,3832654⟩
]

theorem screenA322300Block10912_10944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10912 screenA322300Boundary10944 screenA322300Rows10912_10944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10912 screenA322300Rows10912_10944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10944_10976 : List CellEndpoint := [
  ⟨3550751,3832609⟩,
  ⟨3550702,3832564⟩,
  ⟨3550653,3832519⟩,
  ⟨3550604,3832474⟩,
  ⟨3550555,3832429⟩,
  ⟨3550506,3832384⟩,
  ⟨3550457,3832339⟩,
  ⟨3550407,3832294⟩,
  ⟨3550358,3832249⟩,
  ⟨3550309,3832204⟩,
  ⟨3550260,3832159⟩,
  ⟨3550211,3832115⟩,
  ⟨3550162,3832070⟩,
  ⟨3550113,3832025⟩,
  ⟨3550064,3831980⟩,
  ⟨3550015,3831935⟩,
  ⟨3549966,3831890⟩,
  ⟨3549917,3831845⟩,
  ⟨3549867,3831800⟩,
  ⟨3549818,3831755⟩,
  ⟨3549769,3831711⟩,
  ⟨3549720,3831666⟩,
  ⟨3549671,3831621⟩,
  ⟨3549622,3831576⟩,
  ⟨3549573,3831531⟩,
  ⟨3549524,3831486⟩,
  ⟨3549475,3831441⟩,
  ⟨3549426,3831397⟩,
  ⟨3549377,3831352⟩,
  ⟨3549328,3831307⟩,
  ⟨3549279,3831262⟩,
  ⟨3549230,3831217⟩
]

theorem screenA322300Block10944_10976 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10944 screenA322300Boundary10976 screenA322300Rows10944_10976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10944 screenA322300Rows10944_10976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10976_11008 : List CellEndpoint := [
  ⟨3549181,3831172⟩,
  ⟨3549132,3831128⟩,
  ⟨3549083,3831083⟩,
  ⟨3549034,3831038⟩,
  ⟨3548985,3830993⟩,
  ⟨3548936,3830948⟩,
  ⟨3548887,3830903⟩,
  ⟨3548838,3830859⟩,
  ⟨3548789,3830814⟩,
  ⟨3548740,3830769⟩,
  ⟨3548691,3830724⟩,
  ⟨3548642,3830679⟩,
  ⟨3548593,3830635⟩,
  ⟨3548544,3830590⟩,
  ⟨3548495,3830545⟩,
  ⟨3548446,3830500⟩,
  ⟨3548397,3830456⟩,
  ⟨3548348,3830411⟩,
  ⟨3548299,3830366⟩,
  ⟨3548250,3830321⟩,
  ⟨3548201,3830277⟩,
  ⟨3548152,3830232⟩,
  ⟨3548103,3830187⟩,
  ⟨3548054,3830142⟩,
  ⟨3548005,3830098⟩,
  ⟨3547956,3830053⟩,
  ⟨3547907,3830008⟩,
  ⟨3547859,3829963⟩,
  ⟨3547810,3829919⟩,
  ⟨3547761,3829874⟩,
  ⟨3547712,3829829⟩,
  ⟨3547663,3829784⟩
]

theorem screenA322300Block10976_11008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10976 screenA322300Boundary11008 screenA322300Rows10976_11008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 10976 screenA322300Rows10976_11008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11008_11040 : List CellEndpoint := [
  ⟨3547614,3829740⟩,
  ⟨3547565,3829695⟩,
  ⟨3547516,3829650⟩,
  ⟨3547467,3829606⟩,
  ⟨3547418,3829561⟩,
  ⟨3547369,3829516⟩,
  ⟨3547320,3829472⟩,
  ⟨3547272,3829427⟩,
  ⟨3547223,3829382⟩,
  ⟨3547174,3829338⟩,
  ⟨3547125,3829293⟩,
  ⟨3547076,3829248⟩,
  ⟨3547027,3829203⟩,
  ⟨3546978,3829159⟩,
  ⟨3546929,3829114⟩,
  ⟨3546881,3829069⟩,
  ⟨3546832,3829025⟩,
  ⟨3546783,3828980⟩,
  ⟨3546734,3828936⟩,
  ⟨3546685,3828891⟩,
  ⟨3546636,3828846⟩,
  ⟨3546587,3828802⟩,
  ⟨3546539,3828757⟩,
  ⟨3546490,3828712⟩,
  ⟨3546441,3828668⟩,
  ⟨3546392,3828623⟩,
  ⟨3546343,3828578⟩,
  ⟨3546294,3828534⟩,
  ⟨3546246,3828489⟩,
  ⟨3546197,3828445⟩,
  ⟨3546148,3828400⟩,
  ⟨3546099,3828355⟩
]

theorem screenA322300Block11008_11040 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11008 screenA322300Boundary11040 screenA322300Rows11008_11040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11008 screenA322300Rows11008_11040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11040_11072 : List CellEndpoint := [
  ⟨3546050,3828311⟩,
  ⟨3546002,3828266⟩,
  ⟨3545953,3828222⟩,
  ⟨3545904,3828177⟩,
  ⟨3545855,3828132⟩,
  ⟨3545806,3828088⟩,
  ⟨3545758,3828043⟩,
  ⟨3545709,3827999⟩,
  ⟨3545660,3827954⟩,
  ⟨3545611,3827910⟩,
  ⟨3545563,3827865⟩,
  ⟨3545514,3827820⟩,
  ⟨3545465,3827776⟩,
  ⟨3545416,3827731⟩,
  ⟨3545368,3827687⟩,
  ⟨3545319,3827642⟩,
  ⟨3545270,3827598⟩,
  ⟨3545221,3827553⟩,
  ⟨3545173,3827509⟩,
  ⟨3545124,3827464⟩,
  ⟨3545075,3827420⟩,
  ⟨3545026,3827375⟩,
  ⟨3544978,3827331⟩,
  ⟨3544929,3827286⟩,
  ⟨3544880,3827242⟩,
  ⟨3544832,3827197⟩,
  ⟨3544783,3827153⟩,
  ⟨3544734,3827108⟩,
  ⟨3544685,3827064⟩,
  ⟨3544637,3827019⟩,
  ⟨3544588,3826975⟩,
  ⟨3544539,3826930⟩
]

theorem screenA322300Block11040_11072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11040 screenA322300Boundary11072 screenA322300Rows11040_11072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11040 screenA322300Rows11040_11072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11072_11104 : List CellEndpoint := [
  ⟨3544491,3826886⟩,
  ⟨3544442,3826841⟩,
  ⟨3544393,3826797⟩,
  ⟨3544345,3826752⟩,
  ⟨3544296,3826708⟩,
  ⟨3544247,3826663⟩,
  ⟨3544199,3826619⟩,
  ⟨3544150,3826574⟩,
  ⟨3544101,3826530⟩,
  ⟨3544053,3826485⟩,
  ⟨3544004,3826441⟩,
  ⟨3543955,3826396⟩,
  ⟨3543907,3826352⟩,
  ⟨3543858,3826308⟩,
  ⟨3543809,3826263⟩,
  ⟨3543761,3826219⟩,
  ⟨3543712,3826174⟩,
  ⟨3543664,3826130⟩,
  ⟨3543615,3826085⟩,
  ⟨3543566,3826041⟩,
  ⟨3543518,3825997⟩,
  ⟨3543469,3825952⟩,
  ⟨3543421,3825908⟩,
  ⟨3543372,3825863⟩,
  ⟨3543323,3825819⟩,
  ⟨3543275,3825775⟩,
  ⟨3543226,3825730⟩,
  ⟨3543178,3825686⟩,
  ⟨3543129,3825641⟩,
  ⟨3543080,3825597⟩,
  ⟨3543032,3825553⟩,
  ⟨3542983,3825508⟩
]

theorem screenA322300Block11072_11104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11072 screenA322300Boundary11104 screenA322300Rows11072_11104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11072 screenA322300Rows11072_11104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11104_11136 : List CellEndpoint := [
  ⟨3542935,3825464⟩,
  ⟨3542886,3825420⟩,
  ⟨3542837,3825375⟩,
  ⟨3542789,3825331⟩,
  ⟨3542740,3825287⟩,
  ⟨3542692,3825242⟩,
  ⟨3542643,3825198⟩,
  ⟨3542595,3825153⟩,
  ⟨3542546,3825109⟩,
  ⟨3542498,3825065⟩,
  ⟨3542449,3825020⟩,
  ⟨3542401,3824976⟩,
  ⟨3542352,3824932⟩,
  ⟨3542303,3824887⟩,
  ⟨3542255,3824843⟩,
  ⟨3542206,3824799⟩,
  ⟨3542158,3824755⟩,
  ⟨3542109,3824710⟩,
  ⟨3542061,3824666⟩,
  ⟨3542012,3824622⟩,
  ⟨3541964,3824577⟩,
  ⟨3541915,3824533⟩,
  ⟨3541867,3824489⟩,
  ⟨3541818,3824444⟩,
  ⟨3541770,3824400⟩,
  ⟨3541721,3824356⟩,
  ⟨3541673,3824312⟩,
  ⟨3541624,3824267⟩,
  ⟨3541576,3824223⟩,
  ⟨3541527,3824179⟩,
  ⟨3541479,3824134⟩,
  ⟨3541431,3824090⟩
]

theorem screenA322300Block11104_11136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11104 screenA322300Boundary11136 screenA322300Rows11104_11136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11104 screenA322300Rows11104_11136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11136_11168 : List CellEndpoint := [
  ⟨3541382,3824046⟩,
  ⟨3541334,3824002⟩,
  ⟨3541285,3823957⟩,
  ⟨3541237,3823913⟩,
  ⟨3541188,3823869⟩,
  ⟨3541140,3823825⟩,
  ⟨3541091,3823780⟩,
  ⟨3541043,3823736⟩,
  ⟨3540994,3823692⟩,
  ⟨3540946,3823648⟩,
  ⟨3540898,3823604⟩,
  ⟨3540849,3823559⟩,
  ⟨3540801,3823515⟩,
  ⟨3540752,3823471⟩,
  ⟨3540704,3823427⟩,
  ⟨3540655,3823383⟩,
  ⟨3540607,3823338⟩,
  ⟨3540559,3823294⟩,
  ⟨3540510,3823250⟩,
  ⟨3540462,3823206⟩,
  ⟨3540413,3823162⟩,
  ⟨3540365,3823117⟩,
  ⟨3540317,3823073⟩,
  ⟨3540268,3823029⟩,
  ⟨3540220,3822985⟩,
  ⟨3540171,3822941⟩,
  ⟨3540123,3822896⟩,
  ⟨3540075,3822852⟩,
  ⟨3540026,3822808⟩,
  ⟨3539978,3822764⟩,
  ⟨3539930,3822720⟩,
  ⟨3539881,3822676⟩
]

theorem screenA322300Block11136_11168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11136 screenA322300Boundary11168 screenA322300Rows11136_11168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11136 screenA322300Rows11136_11168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11168_11200 : List CellEndpoint := [
  ⟨3539833,3822632⟩,
  ⟨3539784,3822587⟩,
  ⟨3539736,3822543⟩,
  ⟨3539688,3822499⟩,
  ⟨3539639,3822455⟩,
  ⟨3539591,3822411⟩,
  ⟨3539543,3822367⟩,
  ⟨3539494,3822323⟩,
  ⟨3539446,3822279⟩,
  ⟨3539398,3822234⟩,
  ⟨3539349,3822190⟩,
  ⟨3539301,3822146⟩,
  ⟨3539253,3822102⟩,
  ⟨3539205,3822058⟩,
  ⟨3539156,3822014⟩,
  ⟨3539108,3821970⟩,
  ⟨3539060,3821926⟩,
  ⟨3539011,3821882⟩,
  ⟨3538963,3821838⟩,
  ⟨3538915,3821793⟩,
  ⟨3538866,3821749⟩,
  ⟨3538818,3821705⟩,
  ⟨3538770,3821661⟩,
  ⟨3538722,3821617⟩,
  ⟨3538673,3821573⟩,
  ⟨3538625,3821529⟩,
  ⟨3538577,3821485⟩,
  ⟨3538529,3821441⟩,
  ⟨3538480,3821397⟩,
  ⟨3538432,3821353⟩,
  ⟨3538384,3821309⟩,
  ⟨3538336,3821265⟩
]

theorem screenA322300Block11168_11200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11168 screenA322300Boundary11200 screenA322300Rows11168_11200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11168 screenA322300Rows11168_11200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11200_11232 : List CellEndpoint := [
  ⟨3538287,3821221⟩,
  ⟨3538239,3821177⟩,
  ⟨3538191,3821133⟩,
  ⟨3538143,3821089⟩,
  ⟨3538094,3821045⟩,
  ⟨3538046,3821001⟩,
  ⟨3537998,3820957⟩,
  ⟨3537950,3820913⟩,
  ⟨3537901,3820869⟩,
  ⟨3537853,3820825⟩,
  ⟨3537805,3820781⟩,
  ⟨3537757,3820737⟩,
  ⟨3537709,3820693⟩,
  ⟨3537660,3820649⟩,
  ⟨3537612,3820605⟩,
  ⟨3537564,3820561⟩,
  ⟨3537516,3820517⟩,
  ⟨3537468,3820473⟩,
  ⟨3537419,3820429⟩,
  ⟨3537371,3820385⟩,
  ⟨3537323,3820341⟩,
  ⟨3537275,3820297⟩,
  ⟨3537227,3820253⟩,
  ⟨3537179,3820209⟩,
  ⟨3537130,3820165⟩,
  ⟨3537082,3820121⟩,
  ⟨3537034,3820077⟩,
  ⟨3536986,3820033⟩,
  ⟨3536938,3819989⟩,
  ⟨3536890,3819945⟩,
  ⟨3536842,3819901⟩,
  ⟨3536793,3819857⟩
]

theorem screenA322300Block11200_11232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11200 screenA322300Boundary11232 screenA322300Rows11200_11232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11200 screenA322300Rows11200_11232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows11232_11264 : List CellEndpoint := [
  ⟨3536745,3819813⟩,
  ⟨3536697,3819770⟩,
  ⟨3536649,3819726⟩,
  ⟨3536601,3819682⟩,
  ⟨3536553,3819638⟩,
  ⟨3536505,3819594⟩,
  ⟨3536456,3819550⟩,
  ⟨3536408,3819506⟩,
  ⟨3536360,3819462⟩,
  ⟨3536312,3819418⟩,
  ⟨3536264,3819374⟩,
  ⟨3536216,3819331⟩,
  ⟨3536168,3819287⟩,
  ⟨3536120,3819243⟩,
  ⟨3536072,3819199⟩,
  ⟨3536024,3819155⟩,
  ⟨3535976,3819111⟩,
  ⟨3535927,3819067⟩,
  ⟨3535879,3819023⟩,
  ⟨3535831,3818980⟩,
  ⟨3535783,3818936⟩,
  ⟨3535735,3818892⟩,
  ⟨3535687,3818848⟩,
  ⟨3535639,3818804⟩,
  ⟨3535591,3818760⟩,
  ⟨3535543,3818717⟩,
  ⟨3535495,3818673⟩,
  ⟨3535447,3818629⟩,
  ⟨3535399,3818585⟩,
  ⟨3535351,3818541⟩,
  ⟨3535303,3818497⟩,
  ⟨3535255,3818454⟩
]

theorem screenA322300Block11232_11264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11232 screenA322300Boundary11264 screenA322300Rows11232_11264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 11232 screenA322300Rows11232_11264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows10752_10816 : List CellEndpoint := screenA322300Rows10752_10784++screenA322300Rows10784_10816
theorem screenA322300Block10752_10816 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10752 screenA322300Boundary10816 screenA322300Rows10752_10816 :=
  screenA322300Block10752_10784.append screenA322300Block10784_10816

def screenA322300Rows10816_10880 : List CellEndpoint := screenA322300Rows10816_10848++screenA322300Rows10848_10880
theorem screenA322300Block10816_10880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10816 screenA322300Boundary10880 screenA322300Rows10816_10880 :=
  screenA322300Block10816_10848.append screenA322300Block10848_10880

def screenA322300Rows10752_10880 : List CellEndpoint := screenA322300Rows10752_10816++screenA322300Rows10816_10880
theorem screenA322300Block10752_10880 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10752 screenA322300Boundary10880 screenA322300Rows10752_10880 :=
  screenA322300Block10752_10816.append screenA322300Block10816_10880

def screenA322300Rows10880_10944 : List CellEndpoint := screenA322300Rows10880_10912++screenA322300Rows10912_10944
theorem screenA322300Block10880_10944 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10880 screenA322300Boundary10944 screenA322300Rows10880_10944 :=
  screenA322300Block10880_10912.append screenA322300Block10912_10944

def screenA322300Rows10944_11008 : List CellEndpoint := screenA322300Rows10944_10976++screenA322300Rows10976_11008
theorem screenA322300Block10944_11008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10944 screenA322300Boundary11008 screenA322300Rows10944_11008 :=
  screenA322300Block10944_10976.append screenA322300Block10976_11008

def screenA322300Rows10880_11008 : List CellEndpoint := screenA322300Rows10880_10944++screenA322300Rows10944_11008
theorem screenA322300Block10880_11008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10880 screenA322300Boundary11008 screenA322300Rows10880_11008 :=
  screenA322300Block10880_10944.append screenA322300Block10944_11008

def screenA322300Rows10752_11008 : List CellEndpoint := screenA322300Rows10752_10880++screenA322300Rows10880_11008
theorem screenA322300Block10752_11008 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10752 screenA322300Boundary11008 screenA322300Rows10752_11008 :=
  screenA322300Block10752_10880.append screenA322300Block10880_11008

def screenA322300Rows11008_11072 : List CellEndpoint := screenA322300Rows11008_11040++screenA322300Rows11040_11072
theorem screenA322300Block11008_11072 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11008 screenA322300Boundary11072 screenA322300Rows11008_11072 :=
  screenA322300Block11008_11040.append screenA322300Block11040_11072

def screenA322300Rows11072_11136 : List CellEndpoint := screenA322300Rows11072_11104++screenA322300Rows11104_11136
theorem screenA322300Block11072_11136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11072 screenA322300Boundary11136 screenA322300Rows11072_11136 :=
  screenA322300Block11072_11104.append screenA322300Block11104_11136

def screenA322300Rows11008_11136 : List CellEndpoint := screenA322300Rows11008_11072++screenA322300Rows11072_11136
theorem screenA322300Block11008_11136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11008 screenA322300Boundary11136 screenA322300Rows11008_11136 :=
  screenA322300Block11008_11072.append screenA322300Block11072_11136

def screenA322300Rows11136_11200 : List CellEndpoint := screenA322300Rows11136_11168++screenA322300Rows11168_11200
theorem screenA322300Block11136_11200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11136 screenA322300Boundary11200 screenA322300Rows11136_11200 :=
  screenA322300Block11136_11168.append screenA322300Block11168_11200

def screenA322300Rows11200_11264 : List CellEndpoint := screenA322300Rows11200_11232++screenA322300Rows11232_11264
theorem screenA322300Block11200_11264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11200 screenA322300Boundary11264 screenA322300Rows11200_11264 :=
  screenA322300Block11200_11232.append screenA322300Block11232_11264

def screenA322300Rows11136_11264 : List CellEndpoint := screenA322300Rows11136_11200++screenA322300Rows11200_11264
theorem screenA322300Block11136_11264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11136 screenA322300Boundary11264 screenA322300Rows11136_11264 :=
  screenA322300Block11136_11200.append screenA322300Block11200_11264

def screenA322300Rows11008_11264 : List CellEndpoint := screenA322300Rows11008_11136++screenA322300Rows11136_11264
theorem screenA322300Block11008_11264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary11008 screenA322300Boundary11264 screenA322300Rows11008_11264 :=
  screenA322300Block11008_11136.append screenA322300Block11136_11264

def screenA322300Rows10752_11264 : List CellEndpoint := screenA322300Rows10752_11008++screenA322300Rows11008_11264
theorem screenA322300Block10752_11264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary10752 screenA322300Boundary11264 screenA322300Rows10752_11264 :=
  screenA322300Block10752_11008.append screenA322300Block11008_11264

end V8.RealModel.ScreenGrid
