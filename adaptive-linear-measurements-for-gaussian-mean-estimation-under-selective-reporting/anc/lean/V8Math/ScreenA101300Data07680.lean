import V8Math.ScreenA101300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA101300Rows07680_07712 : List CellEndpoint := [
  ⟨3414175,3703918⟩,
  ⟨3414104,3703852⟩,
  ⟨3414032,3703786⟩,
  ⟨3413960,3703720⟩,
  ⟨3413888,3703654⟩,
  ⟨3413817,3703588⟩,
  ⟨3413745,3703522⟩,
  ⟨3413674,3703456⟩,
  ⟨3413602,3703390⟩,
  ⟨3413530,3703324⟩,
  ⟨3413459,3703258⟩,
  ⟨3413387,3703192⟩,
  ⟨3413315,3703126⟩,
  ⟨3413244,3703060⟩,
  ⟨3413172,3702994⟩,
  ⟨3413101,3702928⟩,
  ⟨3413029,3702863⟩,
  ⟨3412958,3702797⟩,
  ⟨3412886,3702731⟩,
  ⟨3412814,3702665⟩,
  ⟨3412743,3702599⟩,
  ⟨3412671,3702533⟩,
  ⟨3412600,3702467⟩,
  ⟨3412528,3702401⟩,
  ⟨3412457,3702336⟩,
  ⟨3412385,3702270⟩,
  ⟨3412314,3702204⟩,
  ⟨3412242,3702138⟩,
  ⟨3412171,3702072⟩,
  ⟨3412099,3702006⟩,
  ⟨3412028,3701941⟩,
  ⟨3411956,3701875⟩
]

theorem screenA101300Block07680_07712 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07680 screenA101300Boundary07712 screenA101300Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7680 screenA101300Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07712_07744 : List CellEndpoint := [
  ⟨3411885,3701809⟩,
  ⟨3411813,3701743⟩,
  ⟨3411742,3701677⟩,
  ⟨3411671,3701612⟩,
  ⟨3411599,3701546⟩,
  ⟨3411528,3701480⟩,
  ⟨3411456,3701414⟩,
  ⟨3411385,3701349⟩,
  ⟨3411314,3701283⟩,
  ⟨3411242,3701217⟩,
  ⟨3411171,3701152⟩,
  ⟨3411099,3701086⟩,
  ⟨3411028,3701020⟩,
  ⟨3410957,3700954⟩,
  ⟨3410885,3700889⟩,
  ⟨3410814,3700823⟩,
  ⟨3410743,3700757⟩,
  ⟨3410671,3700692⟩,
  ⟨3410600,3700626⟩,
  ⟨3410529,3700560⟩,
  ⟨3410457,3700495⟩,
  ⟨3410386,3700429⟩,
  ⟨3410315,3700364⟩,
  ⟨3410244,3700298⟩,
  ⟨3410172,3700232⟩,
  ⟨3410101,3700167⟩,
  ⟨3410030,3700101⟩,
  ⟨3409958,3700036⟩,
  ⟨3409887,3699970⟩,
  ⟨3409816,3699904⟩,
  ⟨3409745,3699839⟩,
  ⟨3409674,3699773⟩
]

theorem screenA101300Block07712_07744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07712 screenA101300Boundary07744 screenA101300Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7712 screenA101300Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07744_07776 : List CellEndpoint := [
  ⟨3409602,3699708⟩,
  ⟨3409531,3699642⟩,
  ⟨3409460,3699577⟩,
  ⟨3409389,3699511⟩,
  ⟨3409318,3699446⟩,
  ⟨3409246,3699380⟩,
  ⟨3409175,3699315⟩,
  ⟨3409104,3699249⟩,
  ⟨3409033,3699184⟩,
  ⟨3408962,3699118⟩,
  ⟨3408891,3699053⟩,
  ⟨3408820,3698987⟩,
  ⟨3408748,3698922⟩,
  ⟨3408677,3698856⟩,
  ⟨3408606,3698791⟩,
  ⟨3408535,3698725⟩,
  ⟨3408464,3698660⟩,
  ⟨3408393,3698594⟩,
  ⟨3408322,3698529⟩,
  ⟨3408251,3698464⟩,
  ⟨3408180,3698398⟩,
  ⟨3408109,3698333⟩,
  ⟨3408038,3698267⟩,
  ⟨3407967,3698202⟩,
  ⟨3407895,3698137⟩,
  ⟨3407824,3698071⟩,
  ⟨3407753,3698006⟩,
  ⟨3407682,3697941⟩,
  ⟨3407611,3697875⟩,
  ⟨3407540,3697810⟩,
  ⟨3407469,3697745⟩,
  ⟨3407398,3697679⟩
]

theorem screenA101300Block07744_07776 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07744 screenA101300Boundary07776 screenA101300Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7744 screenA101300Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07776_07808 : List CellEndpoint := [
  ⟨3407327,3697614⟩,
  ⟨3407257,3697549⟩,
  ⟨3407186,3697483⟩,
  ⟨3407115,3697418⟩,
  ⟨3407044,3697353⟩,
  ⟨3406973,3697288⟩,
  ⟨3406902,3697222⟩,
  ⟨3406831,3697157⟩,
  ⟨3406760,3697092⟩,
  ⟨3406689,3697027⟩,
  ⟨3406618,3696961⟩,
  ⟨3406547,3696896⟩,
  ⟨3406476,3696831⟩,
  ⟨3406405,3696766⟩,
  ⟨3406335,3696700⟩,
  ⟨3406264,3696635⟩,
  ⟨3406193,3696570⟩,
  ⟨3406122,3696505⟩,
  ⟨3406051,3696440⟩,
  ⟨3405980,3696374⟩,
  ⟨3405910,3696309⟩,
  ⟨3405839,3696244⟩,
  ⟨3405768,3696179⟩,
  ⟨3405697,3696114⟩,
  ⟨3405626,3696049⟩,
  ⟨3405555,3695984⟩,
  ⟨3405485,3695918⟩,
  ⟨3405414,3695853⟩,
  ⟨3405343,3695788⟩,
  ⟨3405272,3695723⟩,
  ⟨3405202,3695658⟩,
  ⟨3405131,3695593⟩
]

theorem screenA101300Block07776_07808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07776 screenA101300Boundary07808 screenA101300Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7776 screenA101300Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07808_07840 : List CellEndpoint := [
  ⟨3405060,3695528⟩,
  ⟨3404989,3695463⟩,
  ⟨3404919,3695398⟩,
  ⟨3404848,3695333⟩,
  ⟨3404777,3695268⟩,
  ⟨3404707,3695203⟩,
  ⟨3404636,3695138⟩,
  ⟨3404565,3695073⟩,
  ⟨3404494,3695008⟩,
  ⟨3404424,3694942⟩,
  ⟨3404353,3694877⟩,
  ⟨3404282,3694812⟩,
  ⟨3404212,3694747⟩,
  ⟨3404141,3694683⟩,
  ⟨3404071,3694618⟩,
  ⟨3404000,3694553⟩,
  ⟨3403929,3694488⟩,
  ⟨3403859,3694423⟩,
  ⟨3403788,3694358⟩,
  ⟨3403717,3694293⟩,
  ⟨3403647,3694228⟩,
  ⟨3403576,3694163⟩,
  ⟨3403506,3694098⟩,
  ⟨3403435,3694033⟩,
  ⟨3403365,3693968⟩,
  ⟨3403294,3693903⟩,
  ⟨3403224,3693838⟩,
  ⟨3403153,3693774⟩,
  ⟨3403082,3693709⟩,
  ⟨3403012,3693644⟩,
  ⟨3402941,3693579⟩,
  ⟨3402871,3693514⟩
]

theorem screenA101300Block07808_07840 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07808 screenA101300Boundary07840 screenA101300Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7808 screenA101300Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07840_07872 : List CellEndpoint := [
  ⟨3402800,3693449⟩,
  ⟨3402730,3693384⟩,
  ⟨3402659,3693320⟩,
  ⟨3402589,3693255⟩,
  ⟨3402518,3693190⟩,
  ⟨3402448,3693125⟩,
  ⟨3402378,3693060⟩,
  ⟨3402307,3692996⟩,
  ⟨3402237,3692931⟩,
  ⟨3402166,3692866⟩,
  ⟨3402096,3692801⟩,
  ⟨3402025,3692736⟩,
  ⟨3401955,3692672⟩,
  ⟨3401885,3692607⟩,
  ⟨3401814,3692542⟩,
  ⟨3401744,3692477⟩,
  ⟨3401673,3692413⟩,
  ⟨3401603,3692348⟩,
  ⟨3401533,3692283⟩,
  ⟨3401462,3692219⟩,
  ⟨3401392,3692154⟩,
  ⟨3401322,3692089⟩,
  ⟨3401251,3692024⟩,
  ⟨3401181,3691960⟩,
  ⟨3401111,3691895⟩,
  ⟨3401040,3691830⟩,
  ⟨3400970,3691766⟩,
  ⟨3400900,3691701⟩,
  ⟨3400829,3691636⟩,
  ⟨3400759,3691572⟩,
  ⟨3400689,3691507⟩,
  ⟨3400618,3691443⟩
]

theorem screenA101300Block07840_07872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07840 screenA101300Boundary07872 screenA101300Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7840 screenA101300Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07872_07904 : List CellEndpoint := [
  ⟨3400548,3691378⟩,
  ⟨3400478,3691313⟩,
  ⟨3400408,3691249⟩,
  ⟨3400337,3691184⟩,
  ⟨3400267,3691120⟩,
  ⟨3400197,3691055⟩,
  ⟨3400127,3690990⟩,
  ⟨3400056,3690926⟩,
  ⟨3399986,3690861⟩,
  ⟨3399916,3690797⟩,
  ⟨3399846,3690732⟩,
  ⟨3399776,3690668⟩,
  ⟨3399705,3690603⟩,
  ⟨3399635,3690539⟩,
  ⟨3399565,3690474⟩,
  ⟨3399495,3690410⟩,
  ⟨3399425,3690345⟩,
  ⟨3399355,3690281⟩,
  ⟨3399284,3690216⟩,
  ⟨3399214,3690152⟩,
  ⟨3399144,3690087⟩,
  ⟨3399074,3690023⟩,
  ⟨3399004,3689958⟩,
  ⟨3398934,3689894⟩,
  ⟨3398864,3689829⟩,
  ⟨3398794,3689765⟩,
  ⟨3398724,3689701⟩,
  ⟨3398654,3689636⟩,
  ⟨3398583,3689572⟩,
  ⟨3398513,3689507⟩,
  ⟨3398443,3689443⟩,
  ⟨3398373,3689379⟩
]

theorem screenA101300Block07872_07904 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07872 screenA101300Boundary07904 screenA101300Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7872 screenA101300Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07904_07936 : List CellEndpoint := [
  ⟨3398303,3689314⟩,
  ⟨3398233,3689250⟩,
  ⟨3398163,3689185⟩,
  ⟨3398093,3689121⟩,
  ⟨3398023,3689057⟩,
  ⟨3397953,3688992⟩,
  ⟨3397883,3688928⟩,
  ⟨3397813,3688864⟩,
  ⟨3397743,3688799⟩,
  ⟨3397673,3688735⟩,
  ⟨3397603,3688671⟩,
  ⟨3397533,3688606⟩,
  ⟨3397463,3688542⟩,
  ⟨3397393,3688478⟩,
  ⟨3397323,3688414⟩,
  ⟨3397253,3688349⟩,
  ⟨3397183,3688285⟩,
  ⟨3397114,3688221⟩,
  ⟨3397044,3688156⟩,
  ⟨3396974,3688092⟩,
  ⟨3396904,3688028⟩,
  ⟨3396834,3687964⟩,
  ⟨3396764,3687900⟩,
  ⟨3396694,3687835⟩,
  ⟨3396624,3687771⟩,
  ⟨3396554,3687707⟩,
  ⟨3396485,3687643⟩,
  ⟨3396415,3687578⟩,
  ⟨3396345,3687514⟩,
  ⟨3396275,3687450⟩,
  ⟨3396205,3687386⟩,
  ⟨3396135,3687322⟩
]

theorem screenA101300Block07904_07936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07904 screenA101300Boundary07936 screenA101300Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7904 screenA101300Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07936_07968 : List CellEndpoint := [
  ⟨3396066,3687258⟩,
  ⟨3395996,3687193⟩,
  ⟨3395926,3687129⟩,
  ⟨3395856,3687065⟩,
  ⟨3395786,3687001⟩,
  ⟨3395717,3686937⟩,
  ⟨3395647,3686873⟩,
  ⟨3395577,3686809⟩,
  ⟨3395507,3686745⟩,
  ⟨3395438,3686681⟩,
  ⟨3395368,3686616⟩,
  ⟨3395298,3686552⟩,
  ⟨3395229,3686488⟩,
  ⟨3395159,3686424⟩,
  ⟨3395089,3686360⟩,
  ⟨3395019,3686296⟩,
  ⟨3394950,3686232⟩,
  ⟨3394880,3686168⟩,
  ⟨3394810,3686104⟩,
  ⟨3394741,3686040⟩,
  ⟨3394671,3685976⟩,
  ⟨3394601,3685912⟩,
  ⟨3394532,3685848⟩,
  ⟨3394462,3685784⟩,
  ⟨3394392,3685720⟩,
  ⟨3394323,3685656⟩,
  ⟨3394253,3685592⟩,
  ⟨3394183,3685528⟩,
  ⟨3394114,3685464⟩,
  ⟨3394044,3685400⟩,
  ⟨3393975,3685336⟩,
  ⟨3393905,3685272⟩
]

theorem screenA101300Block07936_07968 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07936 screenA101300Boundary07968 screenA101300Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7936 screenA101300Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07968_08000 : List CellEndpoint := [
  ⟨3393835,3685208⟩,
  ⟨3393766,3685144⟩,
  ⟨3393696,3685081⟩,
  ⟨3393627,3685017⟩,
  ⟨3393557,3684953⟩,
  ⟨3393488,3684889⟩,
  ⟨3393418,3684825⟩,
  ⟨3393348,3684761⟩,
  ⟨3393279,3684697⟩,
  ⟨3393209,3684633⟩,
  ⟨3393140,3684569⟩,
  ⟨3393070,3684506⟩,
  ⟨3393001,3684442⟩,
  ⟨3392931,3684378⟩,
  ⟨3392862,3684314⟩,
  ⟨3392792,3684250⟩,
  ⟨3392723,3684186⟩,
  ⟨3392654,3684123⟩,
  ⟨3392584,3684059⟩,
  ⟨3392515,3683995⟩,
  ⟨3392445,3683931⟩,
  ⟨3392376,3683867⟩,
  ⟨3392306,3683804⟩,
  ⟨3392237,3683740⟩,
  ⟨3392168,3683676⟩,
  ⟨3392098,3683612⟩,
  ⟨3392029,3683549⟩,
  ⟨3391959,3683485⟩,
  ⟨3391890,3683421⟩,
  ⟨3391821,3683357⟩,
  ⟨3391751,3683294⟩,
  ⟨3391682,3683230⟩
]

theorem screenA101300Block07968_08000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07968 screenA101300Boundary08000 screenA101300Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 7968 screenA101300Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08000_08032 : List CellEndpoint := [
  ⟨3391612,3683166⟩,
  ⟨3391543,3683103⟩,
  ⟨3391474,3683039⟩,
  ⟨3391404,3682975⟩,
  ⟨3391335,3682912⟩,
  ⟨3391266,3682848⟩,
  ⟨3391196,3682784⟩,
  ⟨3391127,3682721⟩,
  ⟨3391058,3682657⟩,
  ⟨3390988,3682593⟩,
  ⟨3390919,3682530⟩,
  ⟨3390850,3682466⟩,
  ⟨3390781,3682402⟩,
  ⟨3390711,3682339⟩,
  ⟨3390642,3682275⟩,
  ⟨3390573,3682212⟩,
  ⟨3390504,3682148⟩,
  ⟨3390434,3682084⟩,
  ⟨3390365,3682021⟩,
  ⟨3390296,3681957⟩,
  ⟨3390227,3681894⟩,
  ⟨3390157,3681830⟩,
  ⟨3390088,3681767⟩,
  ⟨3390019,3681703⟩,
  ⟨3389950,3681639⟩,
  ⟨3389881,3681576⟩,
  ⟨3389811,3681512⟩,
  ⟨3389742,3681449⟩,
  ⟨3389673,3681385⟩,
  ⟨3389604,3681322⟩,
  ⟨3389535,3681258⟩,
  ⟨3389466,3681195⟩
]

theorem screenA101300Block08000_08032 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08000 screenA101300Boundary08032 screenA101300Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8000 screenA101300Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08032_08064 : List CellEndpoint := [
  ⟨3389397,3681131⟩,
  ⟨3389327,3681068⟩,
  ⟨3389258,3681004⟩,
  ⟨3389189,3680941⟩,
  ⟨3389120,3680878⟩,
  ⟨3389051,3680814⟩,
  ⟨3388982,3680751⟩,
  ⟨3388913,3680687⟩,
  ⟨3388844,3680624⟩,
  ⟨3388775,3680560⟩,
  ⟨3388706,3680497⟩,
  ⟨3388636,3680434⟩,
  ⟨3388567,3680370⟩,
  ⟨3388498,3680307⟩,
  ⟨3388429,3680243⟩,
  ⟨3388360,3680180⟩,
  ⟨3388291,3680117⟩,
  ⟨3388222,3680053⟩,
  ⟨3388153,3679990⟩,
  ⟨3388084,3679927⟩,
  ⟨3388015,3679863⟩,
  ⟨3387946,3679800⟩,
  ⟨3387877,3679737⟩,
  ⟨3387808,3679673⟩,
  ⟨3387739,3679610⟩,
  ⟨3387670,3679547⟩,
  ⟨3387601,3679483⟩,
  ⟨3387532,3679420⟩,
  ⟨3387463,3679357⟩,
  ⟨3387395,3679293⟩,
  ⟨3387326,3679230⟩,
  ⟨3387257,3679167⟩
]

theorem screenA101300Block08032_08064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08032 screenA101300Boundary08064 screenA101300Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8032 screenA101300Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08064_08096 : List CellEndpoint := [
  ⟨3387188,3679104⟩,
  ⟨3387119,3679040⟩,
  ⟨3387050,3678977⟩,
  ⟨3386981,3678914⟩,
  ⟨3386912,3678851⟩,
  ⟨3386843,3678787⟩,
  ⟨3386774,3678724⟩,
  ⟨3386705,3678661⟩,
  ⟨3386637,3678598⟩,
  ⟨3386568,3678535⟩,
  ⟨3386499,3678471⟩,
  ⟨3386430,3678408⟩,
  ⟨3386361,3678345⟩,
  ⟨3386292,3678282⟩,
  ⟨3386224,3678219⟩,
  ⟨3386155,3678155⟩,
  ⟨3386086,3678092⟩,
  ⟨3386017,3678029⟩,
  ⟨3385948,3677966⟩,
  ⟨3385880,3677903⟩,
  ⟨3385811,3677840⟩,
  ⟨3385742,3677777⟩,
  ⟨3385673,3677714⟩,
  ⟨3385605,3677650⟩,
  ⟨3385536,3677587⟩,
  ⟨3385467,3677524⟩,
  ⟨3385398,3677461⟩,
  ⟨3385330,3677398⟩,
  ⟨3385261,3677335⟩,
  ⟨3385192,3677272⟩,
  ⟨3385123,3677209⟩,
  ⟨3385055,3677146⟩
]

theorem screenA101300Block08064_08096 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08064 screenA101300Boundary08096 screenA101300Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8064 screenA101300Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08096_08128 : List CellEndpoint := [
  ⟨3384986,3677083⟩,
  ⟨3384917,3677020⟩,
  ⟨3384849,3676957⟩,
  ⟨3384780,3676894⟩,
  ⟨3384711,3676831⟩,
  ⟨3384643,3676768⟩,
  ⟨3384574,3676705⟩,
  ⟨3384505,3676642⟩,
  ⟨3384437,3676579⟩,
  ⟨3384368,3676516⟩,
  ⟨3384299,3676453⟩,
  ⟨3384231,3676390⟩,
  ⟨3384162,3676327⟩,
  ⟨3384094,3676264⟩,
  ⟨3384025,3676201⟩,
  ⟨3383956,3676138⟩,
  ⟨3383888,3676075⟩,
  ⟨3383819,3676012⟩,
  ⟨3383751,3675949⟩,
  ⟨3383682,3675886⟩,
  ⟨3383614,3675823⟩,
  ⟨3383545,3675761⟩,
  ⟨3383477,3675698⟩,
  ⟨3383408,3675635⟩,
  ⟨3383339,3675572⟩,
  ⟨3383271,3675509⟩,
  ⟨3383202,3675446⟩,
  ⟨3383134,3675383⟩,
  ⟨3383065,3675320⟩,
  ⟨3382997,3675258⟩,
  ⟨3382928,3675195⟩,
  ⟨3382860,3675132⟩
]

theorem screenA101300Block08096_08128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08096 screenA101300Boundary08128 screenA101300Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8096 screenA101300Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08128_08160 : List CellEndpoint := [
  ⟨3382791,3675069⟩,
  ⟨3382723,3675006⟩,
  ⟨3382654,3674943⟩,
  ⟨3382586,3674881⟩,
  ⟨3382518,3674818⟩,
  ⟨3382449,3674755⟩,
  ⟨3382381,3674692⟩,
  ⟨3382312,3674629⟩,
  ⟨3382244,3674567⟩,
  ⟨3382175,3674504⟩,
  ⟨3382107,3674441⟩,
  ⟨3382039,3674378⟩,
  ⟨3381970,3674316⟩,
  ⟨3381902,3674253⟩,
  ⟨3381833,3674190⟩,
  ⟨3381765,3674127⟩,
  ⟨3381697,3674065⟩,
  ⟨3381628,3674002⟩,
  ⟨3381560,3673939⟩,
  ⟨3381492,3673877⟩,
  ⟨3381423,3673814⟩,
  ⟨3381355,3673751⟩,
  ⟨3381287,3673689⟩,
  ⟨3381218,3673626⟩,
  ⟨3381150,3673563⟩,
  ⟨3381082,3673501⟩,
  ⟨3381013,3673438⟩,
  ⟨3380945,3673375⟩,
  ⟨3380877,3673313⟩,
  ⟨3380808,3673250⟩,
  ⟨3380740,3673187⟩,
  ⟨3380672,3673125⟩
]

theorem screenA101300Block08128_08160 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08128 screenA101300Boundary08160 screenA101300Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8128 screenA101300Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows08160_08192 : List CellEndpoint := [
  ⟨3380604,3673062⟩,
  ⟨3380535,3673000⟩,
  ⟨3380467,3672937⟩,
  ⟨3380399,3672874⟩,
  ⟨3380331,3672812⟩,
  ⟨3380262,3672749⟩,
  ⟨3380194,3672687⟩,
  ⟨3380126,3672624⟩,
  ⟨3380058,3672562⟩,
  ⟨3379989,3672499⟩,
  ⟨3379921,3672437⟩,
  ⟨3379853,3672374⟩,
  ⟨3379785,3672311⟩,
  ⟨3379717,3672249⟩,
  ⟨3379649,3672186⟩,
  ⟨3379580,3672124⟩,
  ⟨3379512,3672061⟩,
  ⟨3379444,3671999⟩,
  ⟨3379376,3671936⟩,
  ⟨3379308,3671874⟩,
  ⟨3379240,3671811⟩,
  ⟨3379172,3671749⟩,
  ⟨3379103,3671687⟩,
  ⟨3379035,3671624⟩,
  ⟨3378967,3671562⟩,
  ⟨3378899,3671499⟩,
  ⟨3378831,3671437⟩,
  ⟨3378763,3671374⟩,
  ⟨3378695,3671312⟩,
  ⟨3378627,3671249⟩,
  ⟨3378559,3671187⟩,
  ⟨3378491,3671125⟩
]

theorem screenA101300Block08160_08192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08160 screenA101300Boundary08192 screenA101300Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 75000 100 92 1800000 8160 screenA101300Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA101300Rows07680_07744 : List CellEndpoint := screenA101300Rows07680_07712++screenA101300Rows07712_07744
theorem screenA101300Block07680_07744 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07680 screenA101300Boundary07744 screenA101300Rows07680_07744 :=
  screenA101300Block07680_07712.append screenA101300Block07712_07744

def screenA101300Rows07744_07808 : List CellEndpoint := screenA101300Rows07744_07776++screenA101300Rows07776_07808
theorem screenA101300Block07744_07808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07744 screenA101300Boundary07808 screenA101300Rows07744_07808 :=
  screenA101300Block07744_07776.append screenA101300Block07776_07808

def screenA101300Rows07680_07808 : List CellEndpoint := screenA101300Rows07680_07744++screenA101300Rows07744_07808
theorem screenA101300Block07680_07808 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07680 screenA101300Boundary07808 screenA101300Rows07680_07808 :=
  screenA101300Block07680_07744.append screenA101300Block07744_07808

def screenA101300Rows07808_07872 : List CellEndpoint := screenA101300Rows07808_07840++screenA101300Rows07840_07872
theorem screenA101300Block07808_07872 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07808 screenA101300Boundary07872 screenA101300Rows07808_07872 :=
  screenA101300Block07808_07840.append screenA101300Block07840_07872

def screenA101300Rows07872_07936 : List CellEndpoint := screenA101300Rows07872_07904++screenA101300Rows07904_07936
theorem screenA101300Block07872_07936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07872 screenA101300Boundary07936 screenA101300Rows07872_07936 :=
  screenA101300Block07872_07904.append screenA101300Block07904_07936

def screenA101300Rows07808_07936 : List CellEndpoint := screenA101300Rows07808_07872++screenA101300Rows07872_07936
theorem screenA101300Block07808_07936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07808 screenA101300Boundary07936 screenA101300Rows07808_07936 :=
  screenA101300Block07808_07872.append screenA101300Block07872_07936

def screenA101300Rows07680_07936 : List CellEndpoint := screenA101300Rows07680_07808++screenA101300Rows07808_07936
theorem screenA101300Block07680_07936 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07680 screenA101300Boundary07936 screenA101300Rows07680_07936 :=
  screenA101300Block07680_07808.append screenA101300Block07808_07936

def screenA101300Rows07936_08000 : List CellEndpoint := screenA101300Rows07936_07968++screenA101300Rows07968_08000
theorem screenA101300Block07936_08000 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07936 screenA101300Boundary08000 screenA101300Rows07936_08000 :=
  screenA101300Block07936_07968.append screenA101300Block07968_08000

def screenA101300Rows08000_08064 : List CellEndpoint := screenA101300Rows08000_08032++screenA101300Rows08032_08064
theorem screenA101300Block08000_08064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08000 screenA101300Boundary08064 screenA101300Rows08000_08064 :=
  screenA101300Block08000_08032.append screenA101300Block08032_08064

def screenA101300Rows07936_08064 : List CellEndpoint := screenA101300Rows07936_08000++screenA101300Rows08000_08064
theorem screenA101300Block07936_08064 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07936 screenA101300Boundary08064 screenA101300Rows07936_08064 :=
  screenA101300Block07936_08000.append screenA101300Block08000_08064

def screenA101300Rows08064_08128 : List CellEndpoint := screenA101300Rows08064_08096++screenA101300Rows08096_08128
theorem screenA101300Block08064_08128 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08064 screenA101300Boundary08128 screenA101300Rows08064_08128 :=
  screenA101300Block08064_08096.append screenA101300Block08096_08128

def screenA101300Rows08128_08192 : List CellEndpoint := screenA101300Rows08128_08160++screenA101300Rows08160_08192
theorem screenA101300Block08128_08192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08128 screenA101300Boundary08192 screenA101300Rows08128_08192 :=
  screenA101300Block08128_08160.append screenA101300Block08160_08192

def screenA101300Rows08064_08192 : List CellEndpoint := screenA101300Rows08064_08128++screenA101300Rows08128_08192
theorem screenA101300Block08064_08192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary08064 screenA101300Boundary08192 screenA101300Rows08064_08192 :=
  screenA101300Block08064_08128.append screenA101300Block08128_08192

def screenA101300Rows07936_08192 : List CellEndpoint := screenA101300Rows07936_08064++screenA101300Rows08064_08192
theorem screenA101300Block07936_08192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07936 screenA101300Boundary08192 screenA101300Rows07936_08192 :=
  screenA101300Block07936_08064.append screenA101300Block08064_08192

def screenA101300Rows07680_08192 : List CellEndpoint := screenA101300Rows07680_07936++screenA101300Rows07936_08192
theorem screenA101300Block07680_08192 : GridCertificateBlock screenA101300Parameters screenA101300Boundary07680 screenA101300Boundary08192 screenA101300Rows07680_08192 :=
  screenA101300Block07680_07936.append screenA101300Block07936_08192

end V8.RealModel.ScreenGrid
