import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows06656_06688 : List CellEndpoint := [
  ⟨3585972,3863511⟩,
  ⟨3585894,3863437⟩,
  ⟨3585815,3863364⟩,
  ⟨3585736,3863291⟩,
  ⟨3585658,3863217⟩,
  ⟨3585579,3863144⟩,
  ⟨3585501,3863071⟩,
  ⟨3585422,3862997⟩,
  ⟨3585343,3862924⟩,
  ⟨3585265,3862851⟩,
  ⟨3585186,3862778⟩,
  ⟨3585108,3862704⟩,
  ⟨3585029,3862631⟩,
  ⟨3584951,3862558⟩,
  ⟨3584872,3862485⟩,
  ⟨3584793,3862411⟩,
  ⟨3584715,3862338⟩,
  ⟨3584636,3862265⟩,
  ⟨3584558,3862192⟩,
  ⟨3584479,3862119⟩,
  ⟨3584401,3862045⟩,
  ⟨3584322,3861972⟩,
  ⟨3584244,3861899⟩,
  ⟨3584166,3861826⟩,
  ⟨3584087,3861753⟩,
  ⟨3584009,3861680⟩,
  ⟨3583930,3861607⟩,
  ⟨3583852,3861533⟩,
  ⟨3583773,3861460⟩,
  ⟨3583695,3861387⟩,
  ⟨3583617,3861314⟩,
  ⟨3583538,3861241⟩
]

theorem screenA142000Block06656_06688 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06656 screenA142000Boundary06688 screenA142000Rows06656_06688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6656 screenA142000Rows06656_06688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06688_06720 : List CellEndpoint := [
  ⟨3583460,3861168⟩,
  ⟨3583382,3861095⟩,
  ⟨3583303,3861022⟩,
  ⟨3583225,3860949⟩,
  ⟨3583147,3860876⟩,
  ⟨3583068,3860803⟩,
  ⟨3582990,3860730⟩,
  ⟨3582912,3860657⟩,
  ⟨3582833,3860584⟩,
  ⟨3582755,3860511⟩,
  ⟨3582677,3860438⟩,
  ⟨3582599,3860365⟩,
  ⟨3582520,3860292⟩,
  ⟨3582442,3860219⟩,
  ⟨3582364,3860146⟩,
  ⟨3582286,3860073⟩,
  ⟨3582207,3860000⟩,
  ⟨3582129,3859928⟩,
  ⟨3582051,3859855⟩,
  ⟨3581973,3859782⟩,
  ⟨3581895,3859709⟩,
  ⟨3581817,3859636⟩,
  ⟨3581738,3859563⟩,
  ⟨3581660,3859490⟩,
  ⟨3581582,3859418⟩,
  ⟨3581504,3859345⟩,
  ⟨3581426,3859272⟩,
  ⟨3581348,3859199⟩,
  ⟨3581270,3859126⟩,
  ⟨3581192,3859054⟩,
  ⟨3581114,3858981⟩,
  ⟨3581036,3858908⟩
]

theorem screenA142000Block06688_06720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06688 screenA142000Boundary06720 screenA142000Rows06688_06720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6688 screenA142000Rows06688_06720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06720_06752 : List CellEndpoint := [
  ⟨3580958,3858835⟩,
  ⟨3580880,3858763⟩,
  ⟨3580802,3858690⟩,
  ⟨3580724,3858617⟩,
  ⟨3580646,3858544⟩,
  ⟨3580568,3858472⟩,
  ⟨3580490,3858399⟩,
  ⟨3580412,3858326⟩,
  ⟨3580334,3858254⟩,
  ⟨3580256,3858181⟩,
  ⟨3580178,3858108⟩,
  ⟨3580100,3858036⟩,
  ⟨3580022,3857963⟩,
  ⟨3579944,3857890⟩,
  ⟨3579866,3857818⟩,
  ⟨3579788,3857745⟩,
  ⟨3579710,3857673⟩,
  ⟨3579632,3857600⟩,
  ⟨3579555,3857527⟩,
  ⟨3579477,3857455⟩,
  ⟨3579399,3857382⟩,
  ⟨3579321,3857310⟩,
  ⟨3579243,3857237⟩,
  ⟨3579165,3857165⟩,
  ⟨3579088,3857092⟩,
  ⟨3579010,3857020⟩,
  ⟨3578932,3856947⟩,
  ⟨3578854,3856875⟩,
  ⟨3578776,3856802⟩,
  ⟨3578699,3856730⟩,
  ⟨3578621,3856657⟩,
  ⟨3578543,3856585⟩
]

theorem screenA142000Block06720_06752 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06720 screenA142000Boundary06752 screenA142000Rows06720_06752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6720 screenA142000Rows06720_06752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06752_06784 : List CellEndpoint := [
  ⟨3578466,3856512⟩,
  ⟨3578388,3856440⟩,
  ⟨3578310,3856367⟩,
  ⟨3578232,3856295⟩,
  ⟨3578155,3856223⟩,
  ⟨3578077,3856150⟩,
  ⟨3577999,3856078⟩,
  ⟨3577922,3856005⟩,
  ⟨3577844,3855933⟩,
  ⟨3577766,3855861⟩,
  ⟨3577689,3855788⟩,
  ⟨3577611,3855716⟩,
  ⟨3577534,3855644⟩,
  ⟨3577456,3855571⟩,
  ⟨3577378,3855499⟩,
  ⟨3577301,3855427⟩,
  ⟨3577223,3855354⟩,
  ⟨3577146,3855282⟩,
  ⟨3577068,3855210⟩,
  ⟨3576991,3855138⟩,
  ⟨3576913,3855065⟩,
  ⟨3576836,3854993⟩,
  ⟨3576758,3854921⟩,
  ⟨3576681,3854849⟩,
  ⟨3576603,3854776⟩,
  ⟨3576526,3854704⟩,
  ⟨3576448,3854632⟩,
  ⟨3576371,3854560⟩,
  ⟨3576293,3854488⟩,
  ⟨3576216,3854416⟩,
  ⟨3576138,3854343⟩,
  ⟨3576061,3854271⟩
]

theorem screenA142000Block06752_06784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06752 screenA142000Boundary06784 screenA142000Rows06752_06784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6752 screenA142000Rows06752_06784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06784_06816 : List CellEndpoint := [
  ⟨3575983,3854199⟩,
  ⟨3575906,3854127⟩,
  ⟨3575829,3854055⟩,
  ⟨3575751,3853983⟩,
  ⟨3575674,3853911⟩,
  ⟨3575596,3853838⟩,
  ⟨3575519,3853766⟩,
  ⟨3575442,3853694⟩,
  ⟨3575364,3853622⟩,
  ⟨3575287,3853550⟩,
  ⟨3575210,3853478⟩,
  ⟨3575132,3853406⟩,
  ⟨3575055,3853334⟩,
  ⟨3574978,3853262⟩,
  ⟨3574901,3853190⟩,
  ⟨3574823,3853118⟩,
  ⟨3574746,3853046⟩,
  ⟨3574669,3852974⟩,
  ⟨3574592,3852902⟩,
  ⟨3574514,3852830⟩,
  ⟨3574437,3852758⟩,
  ⟨3574360,3852686⟩,
  ⟨3574283,3852614⟩,
  ⟨3574205,3852542⟩,
  ⟨3574128,3852470⟩,
  ⟨3574051,3852399⟩,
  ⟨3573974,3852327⟩,
  ⟨3573897,3852255⟩,
  ⟨3573820,3852183⟩,
  ⟨3573742,3852111⟩,
  ⟨3573665,3852039⟩,
  ⟨3573588,3851967⟩
]

theorem screenA142000Block06784_06816 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06784 screenA142000Boundary06816 screenA142000Rows06784_06816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6784 screenA142000Rows06784_06816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06816_06848 : List CellEndpoint := [
  ⟨3573511,3851895⟩,
  ⟨3573434,3851824⟩,
  ⟨3573357,3851752⟩,
  ⟨3573280,3851680⟩,
  ⟨3573203,3851608⟩,
  ⟨3573126,3851536⟩,
  ⟨3573049,3851465⟩,
  ⟨3572972,3851393⟩,
  ⟨3572895,3851321⟩,
  ⟨3572818,3851249⟩,
  ⟨3572741,3851178⟩,
  ⟨3572664,3851106⟩,
  ⟨3572587,3851034⟩,
  ⟨3572510,3850962⟩,
  ⟨3572433,3850891⟩,
  ⟨3572356,3850819⟩,
  ⟨3572279,3850747⟩,
  ⟨3572202,3850676⟩,
  ⟨3572125,3850604⟩,
  ⟨3572048,3850532⟩,
  ⟨3571971,3850461⟩,
  ⟨3571894,3850389⟩,
  ⟨3571817,3850317⟩,
  ⟨3571740,3850246⟩,
  ⟨3571663,3850174⟩,
  ⟨3571587,3850102⟩,
  ⟨3571510,3850031⟩,
  ⟨3571433,3849959⟩,
  ⟨3571356,3849888⟩,
  ⟨3571279,3849816⟩,
  ⟨3571202,3849745⟩,
  ⟨3571126,3849673⟩
]

theorem screenA142000Block06816_06848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06816 screenA142000Boundary06848 screenA142000Rows06816_06848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6816 screenA142000Rows06816_06848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06848_06880 : List CellEndpoint := [
  ⟨3571049,3849601⟩,
  ⟨3570972,3849530⟩,
  ⟨3570895,3849458⟩,
  ⟨3570819,3849387⟩,
  ⟨3570742,3849315⟩,
  ⟨3570665,3849244⟩,
  ⟨3570588,3849172⟩,
  ⟨3570512,3849101⟩,
  ⟨3570435,3849029⟩,
  ⟨3570358,3848958⟩,
  ⟨3570281,3848887⟩,
  ⟨3570205,3848815⟩,
  ⟨3570128,3848744⟩,
  ⟨3570051,3848672⟩,
  ⟨3569975,3848601⟩,
  ⟨3569898,3848529⟩,
  ⟨3569821,3848458⟩,
  ⟨3569745,3848387⟩,
  ⟨3569668,3848315⟩,
  ⟨3569591,3848244⟩,
  ⟨3569515,3848172⟩,
  ⟨3569438,3848101⟩,
  ⟨3569362,3848030⟩,
  ⟨3569285,3847958⟩,
  ⟨3569208,3847887⟩,
  ⟨3569132,3847816⟩,
  ⟨3569055,3847745⟩,
  ⟨3568979,3847673⟩,
  ⟨3568902,3847602⟩,
  ⟨3568826,3847531⟩,
  ⟨3568749,3847459⟩,
  ⟨3568673,3847388⟩
]

theorem screenA142000Block06848_06880 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06848 screenA142000Boundary06880 screenA142000Rows06848_06880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6848 screenA142000Rows06848_06880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06880_06912 : List CellEndpoint := [
  ⟨3568596,3847317⟩,
  ⟨3568520,3847246⟩,
  ⟨3568443,3847174⟩,
  ⟨3568367,3847103⟩,
  ⟨3568290,3847032⟩,
  ⟨3568214,3846961⟩,
  ⟨3568137,3846890⟩,
  ⟨3568061,3846818⟩,
  ⟨3567985,3846747⟩,
  ⟨3567908,3846676⟩,
  ⟨3567832,3846605⟩,
  ⟨3567755,3846534⟩,
  ⟨3567679,3846463⟩,
  ⟨3567603,3846391⟩,
  ⟨3567526,3846320⟩,
  ⟨3567450,3846249⟩,
  ⟨3567374,3846178⟩,
  ⟨3567297,3846107⟩,
  ⟨3567221,3846036⟩,
  ⟨3567145,3845965⟩,
  ⟨3567068,3845894⟩,
  ⟨3566992,3845823⟩,
  ⟨3566916,3845752⟩,
  ⟨3566839,3845681⟩,
  ⟨3566763,3845610⟩,
  ⟨3566687,3845539⟩,
  ⟨3566611,3845468⟩,
  ⟨3566534,3845397⟩,
  ⟨3566458,3845326⟩,
  ⟨3566382,3845255⟩,
  ⟨3566306,3845184⟩,
  ⟨3566229,3845113⟩
]

theorem screenA142000Block06880_06912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06880 screenA142000Boundary06912 screenA142000Rows06880_06912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6880 screenA142000Rows06880_06912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06912_06944 : List CellEndpoint := [
  ⟨3566153,3845042⟩,
  ⟨3566077,3844971⟩,
  ⟨3566001,3844900⟩,
  ⟨3565925,3844829⟩,
  ⟨3565849,3844758⟩,
  ⟨3565772,3844687⟩,
  ⟨3565696,3844616⟩,
  ⟨3565620,3844545⟩,
  ⟨3565544,3844474⟩,
  ⟨3565468,3844404⟩,
  ⟨3565392,3844333⟩,
  ⟨3565316,3844262⟩,
  ⟨3565240,3844191⟩,
  ⟨3565163,3844120⟩,
  ⟨3565087,3844049⟩,
  ⟨3565011,3843978⟩,
  ⟨3564935,3843908⟩,
  ⟨3564859,3843837⟩,
  ⟨3564783,3843766⟩,
  ⟨3564707,3843695⟩,
  ⟨3564631,3843625⟩,
  ⟨3564555,3843554⟩,
  ⟨3564479,3843483⟩,
  ⟨3564403,3843412⟩,
  ⟨3564327,3843341⟩,
  ⟨3564251,3843271⟩,
  ⟨3564175,3843200⟩,
  ⟨3564099,3843129⟩,
  ⟨3564023,3843059⟩,
  ⟨3563948,3842988⟩,
  ⟨3563872,3842917⟩,
  ⟨3563796,3842847⟩
]

theorem screenA142000Block06912_06944 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06912 screenA142000Boundary06944 screenA142000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6912 screenA142000Rows06912_06944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06944_06976 : List CellEndpoint := [
  ⟨3563720,3842776⟩,
  ⟨3563644,3842705⟩,
  ⟨3563568,3842635⟩,
  ⟨3563492,3842564⟩,
  ⟨3563416,3842493⟩,
  ⟨3563340,3842423⟩,
  ⟨3563265,3842352⟩,
  ⟨3563189,3842281⟩,
  ⟨3563113,3842211⟩,
  ⟨3563037,3842140⟩,
  ⟨3562961,3842070⟩,
  ⟨3562886,3841999⟩,
  ⟨3562810,3841929⟩,
  ⟨3562734,3841858⟩,
  ⟨3562658,3841788⟩,
  ⟨3562582,3841717⟩,
  ⟨3562507,3841646⟩,
  ⟨3562431,3841576⟩,
  ⟨3562355,3841505⟩,
  ⟨3562280,3841435⟩,
  ⟨3562204,3841364⟩,
  ⟨3562128,3841294⟩,
  ⟨3562052,3841223⟩,
  ⟨3561977,3841153⟩,
  ⟨3561901,3841083⟩,
  ⟨3561825,3841012⟩,
  ⟨3561750,3840942⟩,
  ⟨3561674,3840871⟩,
  ⟨3561598,3840801⟩,
  ⟨3561523,3840730⟩,
  ⟨3561447,3840660⟩,
  ⟨3561372,3840590⟩
]

theorem screenA142000Block06944_06976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06944 screenA142000Boundary06976 screenA142000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6944 screenA142000Rows06944_06976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06976_07008 : List CellEndpoint := [
  ⟨3561296,3840519⟩,
  ⟨3561220,3840449⟩,
  ⟨3561145,3840379⟩,
  ⟨3561069,3840308⟩,
  ⟨3560994,3840238⟩,
  ⟨3560918,3840168⟩,
  ⟨3560843,3840097⟩,
  ⟨3560767,3840027⟩,
  ⟨3560691,3839957⟩,
  ⟨3560616,3839886⟩,
  ⟨3560540,3839816⟩,
  ⟨3560465,3839746⟩,
  ⟨3560389,3839675⟩,
  ⟨3560314,3839605⟩,
  ⟨3560238,3839535⟩,
  ⟨3560163,3839465⟩,
  ⟨3560088,3839394⟩,
  ⟨3560012,3839324⟩,
  ⟨3559937,3839254⟩,
  ⟨3559861,3839184⟩,
  ⟨3559786,3839114⟩,
  ⟨3559710,3839043⟩,
  ⟨3559635,3838973⟩,
  ⟨3559560,3838903⟩,
  ⟨3559484,3838833⟩,
  ⟨3559409,3838763⟩,
  ⟨3559333,3838693⟩,
  ⟨3559258,3838622⟩,
  ⟨3559183,3838552⟩,
  ⟨3559107,3838482⟩,
  ⟨3559032,3838412⟩,
  ⟨3558957,3838342⟩
]

theorem screenA142000Block06976_07008 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06976 screenA142000Boundary07008 screenA142000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 6976 screenA142000Rows06976_07008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07008_07040 : List CellEndpoint := [
  ⟨3558881,3838272⟩,
  ⟨3558806,3838202⟩,
  ⟨3558731,3838132⟩,
  ⟨3558656,3838062⟩,
  ⟨3558580,3837992⟩,
  ⟨3558505,3837921⟩,
  ⟨3558430,3837851⟩,
  ⟨3558354,3837781⟩,
  ⟨3558279,3837711⟩,
  ⟨3558204,3837641⟩,
  ⟨3558129,3837571⟩,
  ⟨3558054,3837501⟩,
  ⟨3557978,3837431⟩,
  ⟨3557903,3837361⟩,
  ⟨3557828,3837291⟩,
  ⟨3557753,3837221⟩,
  ⟨3557678,3837151⟩,
  ⟨3557602,3837082⟩,
  ⟨3557527,3837012⟩,
  ⟨3557452,3836942⟩,
  ⟨3557377,3836872⟩,
  ⟨3557302,3836802⟩,
  ⟨3557227,3836732⟩,
  ⟨3557152,3836662⟩,
  ⟨3557077,3836592⟩,
  ⟨3557001,3836522⟩,
  ⟨3556926,3836452⟩,
  ⟨3556851,3836383⟩,
  ⟨3556776,3836313⟩,
  ⟨3556701,3836243⟩,
  ⟨3556626,3836173⟩,
  ⟨3556551,3836103⟩
]

theorem screenA142000Block07008_07040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07008 screenA142000Boundary07040 screenA142000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7008 screenA142000Rows07008_07040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07040_07072 : List CellEndpoint := [
  ⟨3556476,3836033⟩,
  ⟨3556401,3835964⟩,
  ⟨3556326,3835894⟩,
  ⟨3556251,3835824⟩,
  ⟨3556176,3835754⟩,
  ⟨3556101,3835684⟩,
  ⟨3556026,3835615⟩,
  ⟨3555951,3835545⟩,
  ⟨3555876,3835475⟩,
  ⟨3555801,3835405⟩,
  ⟨3555726,3835336⟩,
  ⟨3555652,3835266⟩,
  ⟨3555577,3835196⟩,
  ⟨3555502,3835127⟩,
  ⟨3555427,3835057⟩,
  ⟨3555352,3834987⟩,
  ⟨3555277,3834918⟩,
  ⟨3555202,3834848⟩,
  ⟨3555127,3834778⟩,
  ⟨3555052,3834709⟩,
  ⟨3554978,3834639⟩,
  ⟨3554903,3834569⟩,
  ⟨3554828,3834500⟩,
  ⟨3554753,3834430⟩,
  ⟨3554678,3834361⟩,
  ⟨3554603,3834291⟩,
  ⟨3554529,3834221⟩,
  ⟨3554454,3834152⟩,
  ⟨3554379,3834082⟩,
  ⟨3554304,3834013⟩,
  ⟨3554230,3833943⟩,
  ⟨3554155,3833874⟩
]

theorem screenA142000Block07040_07072 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07040 screenA142000Boundary07072 screenA142000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7040 screenA142000Rows07040_07072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07072_07104 : List CellEndpoint := [
  ⟨3554080,3833804⟩,
  ⟨3554005,3833734⟩,
  ⟨3553931,3833665⟩,
  ⟨3553856,3833595⟩,
  ⟨3553781,3833526⟩,
  ⟨3553707,3833456⟩,
  ⟨3553632,3833387⟩,
  ⟨3553557,3833318⟩,
  ⟨3553483,3833248⟩,
  ⟨3553408,3833179⟩,
  ⟨3553333,3833109⟩,
  ⟨3553259,3833040⟩,
  ⟨3553184,3832970⟩,
  ⟨3553109,3832901⟩,
  ⟨3553035,3832831⟩,
  ⟨3552960,3832762⟩,
  ⟨3552886,3832693⟩,
  ⟨3552811,3832623⟩,
  ⟨3552736,3832554⟩,
  ⟨3552662,3832485⟩,
  ⟨3552587,3832415⟩,
  ⟨3552513,3832346⟩,
  ⟨3552438,3832276⟩,
  ⟨3552364,3832207⟩,
  ⟨3552289,3832138⟩,
  ⟨3552215,3832068⟩,
  ⟨3552140,3831999⟩,
  ⟨3552066,3831930⟩,
  ⟨3551991,3831861⟩,
  ⟨3551917,3831791⟩,
  ⟨3551842,3831722⟩,
  ⟨3551768,3831653⟩
]

theorem screenA142000Block07072_07104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07072 screenA142000Boundary07104 screenA142000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7072 screenA142000Rows07072_07104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07104_07136 : List CellEndpoint := [
  ⟨3551693,3831584⟩,
  ⟨3551619,3831514⟩,
  ⟨3551544,3831445⟩,
  ⟨3551470,3831376⟩,
  ⟨3551396,3831307⟩,
  ⟨3551321,3831237⟩,
  ⟨3551247,3831168⟩,
  ⟨3551172,3831099⟩,
  ⟨3551098,3831030⟩,
  ⟨3551024,3830961⟩,
  ⟨3550949,3830891⟩,
  ⟨3550875,3830822⟩,
  ⟨3550801,3830753⟩,
  ⟨3550726,3830684⟩,
  ⟨3550652,3830615⟩,
  ⟨3550578,3830546⟩,
  ⟨3550503,3830477⟩,
  ⟨3550429,3830407⟩,
  ⟨3550355,3830338⟩,
  ⟨3550280,3830269⟩,
  ⟨3550206,3830200⟩,
  ⟨3550132,3830131⟩,
  ⟨3550058,3830062⟩,
  ⟨3549983,3829993⟩,
  ⟨3549909,3829924⟩,
  ⟨3549835,3829855⟩,
  ⟨3549761,3829786⟩,
  ⟨3549686,3829717⟩,
  ⟨3549612,3829648⟩,
  ⟨3549538,3829579⟩,
  ⟨3549464,3829510⟩,
  ⟨3549390,3829441⟩
]

theorem screenA142000Block07104_07136 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07104 screenA142000Boundary07136 screenA142000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7104 screenA142000Rows07104_07136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows07136_07168 : List CellEndpoint := [
  ⟨3549315,3829372⟩,
  ⟨3549241,3829303⟩,
  ⟨3549167,3829234⟩,
  ⟨3549093,3829165⟩,
  ⟨3549019,3829096⟩,
  ⟨3548945,3829027⟩,
  ⟨3548871,3828958⟩,
  ⟨3548797,3828889⟩,
  ⟨3548722,3828820⟩,
  ⟨3548648,3828751⟩,
  ⟨3548574,3828683⟩,
  ⟨3548500,3828614⟩,
  ⟨3548426,3828545⟩,
  ⟨3548352,3828476⟩,
  ⟨3548278,3828407⟩,
  ⟨3548204,3828338⟩,
  ⟨3548130,3828269⟩,
  ⟨3548056,3828200⟩,
  ⟨3547982,3828132⟩,
  ⟨3547908,3828063⟩,
  ⟨3547834,3827994⟩,
  ⟨3547760,3827925⟩,
  ⟨3547686,3827856⟩,
  ⟨3547612,3827788⟩,
  ⟨3547538,3827719⟩,
  ⟨3547464,3827650⟩,
  ⟨3547390,3827581⟩,
  ⟨3547316,3827513⟩,
  ⟨3547242,3827444⟩,
  ⟨3547168,3827375⟩,
  ⟨3547094,3827306⟩,
  ⟨3547020,3827238⟩
]

theorem screenA142000Block07136_07168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07136 screenA142000Boundary07168 screenA142000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 7136 screenA142000Rows07136_07168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows06656_06720 : List CellEndpoint := screenA142000Rows06656_06688++screenA142000Rows06688_06720
theorem screenA142000Block06656_06720 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06656 screenA142000Boundary06720 screenA142000Rows06656_06720 :=
  screenA142000Block06656_06688.append screenA142000Block06688_06720

def screenA142000Rows06720_06784 : List CellEndpoint := screenA142000Rows06720_06752++screenA142000Rows06752_06784
theorem screenA142000Block06720_06784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06720 screenA142000Boundary06784 screenA142000Rows06720_06784 :=
  screenA142000Block06720_06752.append screenA142000Block06752_06784

def screenA142000Rows06656_06784 : List CellEndpoint := screenA142000Rows06656_06720++screenA142000Rows06720_06784
theorem screenA142000Block06656_06784 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06656 screenA142000Boundary06784 screenA142000Rows06656_06784 :=
  screenA142000Block06656_06720.append screenA142000Block06720_06784

def screenA142000Rows06784_06848 : List CellEndpoint := screenA142000Rows06784_06816++screenA142000Rows06816_06848
theorem screenA142000Block06784_06848 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06784 screenA142000Boundary06848 screenA142000Rows06784_06848 :=
  screenA142000Block06784_06816.append screenA142000Block06816_06848

def screenA142000Rows06848_06912 : List CellEndpoint := screenA142000Rows06848_06880++screenA142000Rows06880_06912
theorem screenA142000Block06848_06912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06848 screenA142000Boundary06912 screenA142000Rows06848_06912 :=
  screenA142000Block06848_06880.append screenA142000Block06880_06912

def screenA142000Rows06784_06912 : List CellEndpoint := screenA142000Rows06784_06848++screenA142000Rows06848_06912
theorem screenA142000Block06784_06912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06784 screenA142000Boundary06912 screenA142000Rows06784_06912 :=
  screenA142000Block06784_06848.append screenA142000Block06848_06912

def screenA142000Rows06656_06912 : List CellEndpoint := screenA142000Rows06656_06784++screenA142000Rows06784_06912
theorem screenA142000Block06656_06912 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06656 screenA142000Boundary06912 screenA142000Rows06656_06912 :=
  screenA142000Block06656_06784.append screenA142000Block06784_06912

def screenA142000Rows06912_06976 : List CellEndpoint := screenA142000Rows06912_06944++screenA142000Rows06944_06976
theorem screenA142000Block06912_06976 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06912 screenA142000Boundary06976 screenA142000Rows06912_06976 :=
  screenA142000Block06912_06944.append screenA142000Block06944_06976

def screenA142000Rows06976_07040 : List CellEndpoint := screenA142000Rows06976_07008++screenA142000Rows07008_07040
theorem screenA142000Block06976_07040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06976 screenA142000Boundary07040 screenA142000Rows06976_07040 :=
  screenA142000Block06976_07008.append screenA142000Block07008_07040

def screenA142000Rows06912_07040 : List CellEndpoint := screenA142000Rows06912_06976++screenA142000Rows06976_07040
theorem screenA142000Block06912_07040 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06912 screenA142000Boundary07040 screenA142000Rows06912_07040 :=
  screenA142000Block06912_06976.append screenA142000Block06976_07040

def screenA142000Rows07040_07104 : List CellEndpoint := screenA142000Rows07040_07072++screenA142000Rows07072_07104
theorem screenA142000Block07040_07104 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07040 screenA142000Boundary07104 screenA142000Rows07040_07104 :=
  screenA142000Block07040_07072.append screenA142000Block07072_07104

def screenA142000Rows07104_07168 : List CellEndpoint := screenA142000Rows07104_07136++screenA142000Rows07136_07168
theorem screenA142000Block07104_07168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07104 screenA142000Boundary07168 screenA142000Rows07104_07168 :=
  screenA142000Block07104_07136.append screenA142000Block07136_07168

def screenA142000Rows07040_07168 : List CellEndpoint := screenA142000Rows07040_07104++screenA142000Rows07104_07168
theorem screenA142000Block07040_07168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary07040 screenA142000Boundary07168 screenA142000Rows07040_07168 :=
  screenA142000Block07040_07104.append screenA142000Block07104_07168

def screenA142000Rows06912_07168 : List CellEndpoint := screenA142000Rows06912_07040++screenA142000Rows07040_07168
theorem screenA142000Block06912_07168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06912 screenA142000Boundary07168 screenA142000Rows06912_07168 :=
  screenA142000Block06912_07040.append screenA142000Block07040_07168

def screenA142000Rows06656_07168 : List CellEndpoint := screenA142000Rows06656_06912++screenA142000Rows06912_07168
theorem screenA142000Block06656_07168 : GridCertificateBlock screenA142000Parameters screenA142000Boundary06656 screenA142000Boundary07168 screenA142000Rows06656_07168 :=
  screenA142000Block06656_06912.append screenA142000Block06912_07168

end V8.RealModel.ScreenGrid
