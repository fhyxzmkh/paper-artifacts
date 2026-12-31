import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows07680_07712 : List CellEndpoint := [
  ⟨3569647,3848544⟩,
  ⟨3569578,3848481⟩,
  ⟨3569510,3848417⟩,
  ⟨3569441,3848353⟩,
  ⟨3569373,3848289⟩,
  ⟨3569304,3848225⟩,
  ⟨3569235,3848162⟩,
  ⟨3569167,3848098⟩,
  ⟨3569098,3848034⟩,
  ⟨3569029,3847970⟩,
  ⟨3568961,3847907⟩,
  ⟨3568892,3847843⟩,
  ⟨3568824,3847779⟩,
  ⟨3568755,3847716⟩,
  ⟨3568687,3847652⟩,
  ⟨3568618,3847588⟩,
  ⟨3568549,3847524⟩,
  ⟨3568481,3847461⟩,
  ⟨3568412,3847397⟩,
  ⟨3568344,3847333⟩,
  ⟨3568275,3847270⟩,
  ⟨3568207,3847206⟩,
  ⟨3568138,3847142⟩,
  ⟨3568070,3847079⟩,
  ⟨3568001,3847015⟩,
  ⟨3567933,3846952⟩,
  ⟨3567864,3846888⟩,
  ⟨3567796,3846824⟩,
  ⟨3567727,3846761⟩,
  ⟨3567659,3846697⟩,
  ⟨3567590,3846634⟩,
  ⟨3567522,3846570⟩
]

theorem screenA175400Block07680_07712 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07680 screenA175400Boundary07712 screenA175400Rows07680_07712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7680 screenA175400Rows07680_07712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07712_07744 : List CellEndpoint := [
  ⟨3567454,3846506⟩,
  ⟨3567385,3846443⟩,
  ⟨3567317,3846379⟩,
  ⟨3567248,3846316⟩,
  ⟨3567180,3846252⟩,
  ⟨3567111,3846189⟩,
  ⟨3567043,3846125⟩,
  ⟨3566975,3846062⟩,
  ⟨3566906,3845998⟩,
  ⟨3566838,3845935⟩,
  ⟨3566770,3845871⟩,
  ⟨3566701,3845808⟩,
  ⟨3566633,3845744⟩,
  ⟨3566565,3845681⟩,
  ⟨3566496,3845617⟩,
  ⟨3566428,3845554⟩,
  ⟨3566360,3845490⟩,
  ⟨3566291,3845427⟩,
  ⟨3566223,3845363⟩,
  ⟨3566155,3845300⟩,
  ⟨3566086,3845236⟩,
  ⟨3566018,3845173⟩,
  ⟨3565950,3845110⟩,
  ⟨3565882,3845046⟩,
  ⟨3565813,3844983⟩,
  ⟨3565745,3844919⟩,
  ⟨3565677,3844856⟩,
  ⟨3565609,3844793⟩,
  ⟨3565540,3844729⟩,
  ⟨3565472,3844666⟩,
  ⟨3565404,3844603⟩,
  ⟨3565336,3844539⟩
]

theorem screenA175400Block07712_07744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07712 screenA175400Boundary07744 screenA175400Rows07712_07744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7712 screenA175400Rows07712_07744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07744_07776 : List CellEndpoint := [
  ⟨3565268,3844476⟩,
  ⟨3565199,3844413⟩,
  ⟨3565131,3844349⟩,
  ⟨3565063,3844286⟩,
  ⟨3564995,3844223⟩,
  ⟨3564927,3844159⟩,
  ⟨3564858,3844096⟩,
  ⟨3564790,3844033⟩,
  ⟨3564722,3843969⟩,
  ⟨3564654,3843906⟩,
  ⟨3564586,3843843⟩,
  ⟨3564518,3843780⟩,
  ⟨3564450,3843716⟩,
  ⟨3564382,3843653⟩,
  ⟨3564313,3843590⟩,
  ⟨3564245,3843527⟩,
  ⟨3564177,3843463⟩,
  ⟨3564109,3843400⟩,
  ⟨3564041,3843337⟩,
  ⟨3563973,3843274⟩,
  ⟨3563905,3843211⟩,
  ⟨3563837,3843147⟩,
  ⟨3563769,3843084⟩,
  ⟨3563701,3843021⟩,
  ⟨3563633,3842958⟩,
  ⟨3563565,3842895⟩,
  ⟨3563497,3842831⟩,
  ⟨3563429,3842768⟩,
  ⟨3563361,3842705⟩,
  ⟨3563293,3842642⟩,
  ⟨3563225,3842579⟩,
  ⟨3563157,3842516⟩
]

theorem screenA175400Block07744_07776 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07744 screenA175400Boundary07776 screenA175400Rows07744_07776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7744 screenA175400Rows07744_07776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07776_07808 : List CellEndpoint := [
  ⟨3563089,3842453⟩,
  ⟨3563021,3842390⟩,
  ⟨3562953,3842327⟩,
  ⟨3562885,3842263⟩,
  ⟨3562817,3842200⟩,
  ⟨3562749,3842137⟩,
  ⟨3562681,3842074⟩,
  ⟨3562613,3842011⟩,
  ⟨3562545,3841948⟩,
  ⟨3562478,3841885⟩,
  ⟨3562410,3841822⟩,
  ⟨3562342,3841759⟩,
  ⟨3562274,3841696⟩,
  ⟨3562206,3841633⟩,
  ⟨3562138,3841570⟩,
  ⟨3562070,3841507⟩,
  ⟨3562002,3841444⟩,
  ⟨3561935,3841381⟩,
  ⟨3561867,3841318⟩,
  ⟨3561799,3841255⟩,
  ⟨3561731,3841192⟩,
  ⟨3561663,3841129⟩,
  ⟨3561596,3841066⟩,
  ⟨3561528,3841003⟩,
  ⟨3561460,3840940⟩,
  ⟨3561392,3840877⟩,
  ⟨3561324,3840814⟩,
  ⟨3561257,3840751⟩,
  ⟨3561189,3840689⟩,
  ⟨3561121,3840626⟩,
  ⟨3561053,3840563⟩,
  ⟨3560986,3840500⟩
]

theorem screenA175400Block07776_07808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07776 screenA175400Boundary07808 screenA175400Rows07776_07808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7776 screenA175400Rows07776_07808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07808_07840 : List CellEndpoint := [
  ⟨3560918,3840437⟩,
  ⟨3560850,3840374⟩,
  ⟨3560783,3840311⟩,
  ⟨3560715,3840248⟩,
  ⟨3560647,3840186⟩,
  ⟨3560579,3840123⟩,
  ⟨3560512,3840060⟩,
  ⟨3560444,3839997⟩,
  ⟨3560376,3839934⟩,
  ⟨3560309,3839871⟩,
  ⟨3560241,3839809⟩,
  ⟨3560173,3839746⟩,
  ⟨3560106,3839683⟩,
  ⟨3560038,3839620⟩,
  ⟨3559970,3839557⟩,
  ⟨3559903,3839495⟩,
  ⟨3559835,3839432⟩,
  ⟨3559768,3839369⟩,
  ⟨3559700,3839306⟩,
  ⟨3559632,3839244⟩,
  ⟨3559565,3839181⟩,
  ⟨3559497,3839118⟩,
  ⟨3559430,3839055⟩,
  ⟨3559362,3838993⟩,
  ⟨3559295,3838930⟩,
  ⟨3559227,3838867⟩,
  ⟨3559160,3838805⟩,
  ⟨3559092,3838742⟩,
  ⟨3559024,3838679⟩,
  ⟨3558957,3838617⟩,
  ⟨3558889,3838554⟩,
  ⟨3558822,3838491⟩
]

theorem screenA175400Block07808_07840 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07808 screenA175400Boundary07840 screenA175400Rows07808_07840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7808 screenA175400Rows07808_07840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07840_07872 : List CellEndpoint := [
  ⟨3558754,3838429⟩,
  ⟨3558687,3838366⟩,
  ⟨3558619,3838303⟩,
  ⟨3558552,3838241⟩,
  ⟨3558484,3838178⟩,
  ⟨3558417,3838115⟩,
  ⟨3558350,3838053⟩,
  ⟨3558282,3837990⟩,
  ⟨3558215,3837928⟩,
  ⟨3558147,3837865⟩,
  ⟨3558080,3837802⟩,
  ⟨3558012,3837740⟩,
  ⟨3557945,3837677⟩,
  ⟨3557878,3837615⟩,
  ⟨3557810,3837552⟩,
  ⟨3557743,3837490⟩,
  ⟨3557675,3837427⟩,
  ⟨3557608,3837364⟩,
  ⟨3557541,3837302⟩,
  ⟨3557473,3837239⟩,
  ⟨3557406,3837177⟩,
  ⟨3557339,3837114⟩,
  ⟨3557271,3837052⟩,
  ⟨3557204,3836989⟩,
  ⟨3557137,3836927⟩,
  ⟨3557069,3836864⟩,
  ⟨3557002,3836802⟩,
  ⟨3556935,3836740⟩,
  ⟨3556867,3836677⟩,
  ⟨3556800,3836615⟩,
  ⟨3556733,3836552⟩,
  ⟨3556665,3836490⟩
]

theorem screenA175400Block07840_07872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07840 screenA175400Boundary07872 screenA175400Rows07840_07872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7840 screenA175400Rows07840_07872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07872_07904 : List CellEndpoint := [
  ⟨3556598,3836427⟩,
  ⟨3556531,3836365⟩,
  ⟨3556464,3836302⟩,
  ⟨3556396,3836240⟩,
  ⟨3556329,3836178⟩,
  ⟨3556262,3836115⟩,
  ⟨3556195,3836053⟩,
  ⟨3556127,3835991⟩,
  ⟨3556060,3835928⟩,
  ⟨3555993,3835866⟩,
  ⟨3555926,3835803⟩,
  ⟨3555859,3835741⟩,
  ⟨3555791,3835679⟩,
  ⟨3555724,3835616⟩,
  ⟨3555657,3835554⟩,
  ⟨3555590,3835492⟩,
  ⟨3555523,3835429⟩,
  ⟨3555456,3835367⟩,
  ⟨3555388,3835305⟩,
  ⟨3555321,3835242⟩,
  ⟨3555254,3835180⟩,
  ⟨3555187,3835118⟩,
  ⟨3555120,3835056⟩,
  ⟨3555053,3834993⟩,
  ⟨3554986,3834931⟩,
  ⟨3554919,3834869⟩,
  ⟨3554852,3834807⟩,
  ⟨3554784,3834744⟩,
  ⟨3554717,3834682⟩,
  ⟨3554650,3834620⟩,
  ⟨3554583,3834558⟩,
  ⟨3554516,3834495⟩
]

theorem screenA175400Block07872_07904 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07872 screenA175400Boundary07904 screenA175400Rows07872_07904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7872 screenA175400Rows07872_07904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07904_07936 : List CellEndpoint := [
  ⟨3554449,3834433⟩,
  ⟨3554382,3834371⟩,
  ⟨3554315,3834309⟩,
  ⟨3554248,3834247⟩,
  ⟨3554181,3834185⟩,
  ⟨3554114,3834122⟩,
  ⟨3554047,3834060⟩,
  ⟨3553980,3833998⟩,
  ⟨3553913,3833936⟩,
  ⟨3553846,3833874⟩,
  ⟨3553779,3833812⟩,
  ⟨3553712,3833749⟩,
  ⟨3553645,3833687⟩,
  ⟨3553578,3833625⟩,
  ⟨3553511,3833563⟩,
  ⟨3553444,3833501⟩,
  ⟨3553378,3833439⟩,
  ⟨3553311,3833377⟩,
  ⟨3553244,3833315⟩,
  ⟨3553177,3833253⟩,
  ⟨3553110,3833191⟩,
  ⟨3553043,3833129⟩,
  ⟨3552976,3833067⟩,
  ⟨3552909,3833004⟩,
  ⟨3552842,3832942⟩,
  ⟨3552776,3832880⟩,
  ⟨3552709,3832818⟩,
  ⟨3552642,3832756⟩,
  ⟨3552575,3832694⟩,
  ⟨3552508,3832632⟩,
  ⟨3552441,3832570⟩,
  ⟨3552374,3832508⟩
]

theorem screenA175400Block07904_07936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07904 screenA175400Boundary07936 screenA175400Rows07904_07936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7904 screenA175400Rows07904_07936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07936_07968 : List CellEndpoint := [
  ⟨3552308,3832446⟩,
  ⟨3552241,3832384⟩,
  ⟨3552174,3832322⟩,
  ⟨3552107,3832260⟩,
  ⟨3552040,3832199⟩,
  ⟨3551974,3832137⟩,
  ⟨3551907,3832075⟩,
  ⟨3551840,3832013⟩,
  ⟨3551773,3831951⟩,
  ⟨3551707,3831889⟩,
  ⟨3551640,3831827⟩,
  ⟨3551573,3831765⟩,
  ⟨3551506,3831703⟩,
  ⟨3551440,3831641⟩,
  ⟨3551373,3831579⟩,
  ⟨3551306,3831517⟩,
  ⟨3551240,3831456⟩,
  ⟨3551173,3831394⟩,
  ⟨3551106,3831332⟩,
  ⟨3551039,3831270⟩,
  ⟨3550973,3831208⟩,
  ⟨3550906,3831146⟩,
  ⟨3550839,3831085⟩,
  ⟨3550773,3831023⟩,
  ⟨3550706,3830961⟩,
  ⟨3550639,3830899⟩,
  ⟨3550573,3830837⟩,
  ⟨3550506,3830775⟩,
  ⟨3550440,3830714⟩,
  ⟨3550373,3830652⟩,
  ⟨3550306,3830590⟩,
  ⟨3550240,3830528⟩
]

theorem screenA175400Block07936_07968 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07936 screenA175400Boundary07968 screenA175400Rows07936_07968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7936 screenA175400Rows07936_07968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07968_08000 : List CellEndpoint := [
  ⟨3550173,3830467⟩,
  ⟨3550107,3830405⟩,
  ⟨3550040,3830343⟩,
  ⟨3549973,3830281⟩,
  ⟨3549907,3830220⟩,
  ⟨3549840,3830158⟩,
  ⟨3549774,3830096⟩,
  ⟨3549707,3830034⟩,
  ⟨3549641,3829973⟩,
  ⟨3549574,3829911⟩,
  ⟨3549508,3829849⟩,
  ⟨3549441,3829788⟩,
  ⟨3549374,3829726⟩,
  ⟨3549308,3829664⟩,
  ⟨3549241,3829603⟩,
  ⟨3549175,3829541⟩,
  ⟨3549109,3829479⟩,
  ⟨3549042,3829418⟩,
  ⟨3548976,3829356⟩,
  ⟨3548909,3829294⟩,
  ⟨3548843,3829233⟩,
  ⟨3548776,3829171⟩,
  ⟨3548710,3829110⟩,
  ⟨3548643,3829048⟩,
  ⟨3548577,3828986⟩,
  ⟨3548510,3828925⟩,
  ⟨3548444,3828863⟩,
  ⟨3548378,3828802⟩,
  ⟨3548311,3828740⟩,
  ⟨3548245,3828678⟩,
  ⟨3548178,3828617⟩,
  ⟨3548112,3828555⟩
]

theorem screenA175400Block07968_08000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07968 screenA175400Boundary08000 screenA175400Rows07968_08000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 7968 screenA175400Rows07968_08000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08000_08032 : List CellEndpoint := [
  ⟨3548046,3828494⟩,
  ⟨3547979,3828432⟩,
  ⟨3547913,3828371⟩,
  ⟨3547847,3828309⟩,
  ⟨3547780,3828248⟩,
  ⟨3547714,3828186⟩,
  ⟨3547648,3828125⟩,
  ⟨3547581,3828063⟩,
  ⟨3547515,3828002⟩,
  ⟨3547449,3827940⟩,
  ⟨3547382,3827879⟩,
  ⟨3547316,3827817⟩,
  ⟨3547250,3827756⟩,
  ⟨3547184,3827694⟩,
  ⟨3547117,3827633⟩,
  ⟨3547051,3827571⟩,
  ⟨3546985,3827510⟩,
  ⟨3546919,3827449⟩,
  ⟨3546852,3827387⟩,
  ⟨3546786,3827326⟩,
  ⟨3546720,3827264⟩,
  ⟨3546654,3827203⟩,
  ⟨3546587,3827142⟩,
  ⟨3546521,3827080⟩,
  ⟨3546455,3827019⟩,
  ⟨3546389,3826957⟩,
  ⟨3546323,3826896⟩,
  ⟨3546256,3826835⟩,
  ⟨3546190,3826773⟩,
  ⟨3546124,3826712⟩,
  ⟨3546058,3826651⟩,
  ⟨3545992,3826589⟩
]

theorem screenA175400Block08000_08032 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08000 screenA175400Boundary08032 screenA175400Rows08000_08032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8000 screenA175400Rows08000_08032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08032_08064 : List CellEndpoint := [
  ⟨3545926,3826528⟩,
  ⟨3545859,3826467⟩,
  ⟨3545793,3826405⟩,
  ⟨3545727,3826344⟩,
  ⟨3545661,3826283⟩,
  ⟨3545595,3826221⟩,
  ⟨3545529,3826160⟩,
  ⟨3545463,3826099⟩,
  ⟨3545397,3826038⟩,
  ⟨3545331,3825976⟩,
  ⟨3545265,3825915⟩,
  ⟨3545198,3825854⟩,
  ⟨3545132,3825793⟩,
  ⟨3545066,3825731⟩,
  ⟨3545000,3825670⟩,
  ⟨3544934,3825609⟩,
  ⟨3544868,3825548⟩,
  ⟨3544802,3825486⟩,
  ⟨3544736,3825425⟩,
  ⟨3544670,3825364⟩,
  ⟨3544604,3825303⟩,
  ⟨3544538,3825242⟩,
  ⟨3544472,3825181⟩,
  ⟨3544406,3825119⟩,
  ⟨3544340,3825058⟩,
  ⟨3544274,3824997⟩,
  ⟨3544208,3824936⟩,
  ⟨3544142,3824875⟩,
  ⟨3544076,3824814⟩,
  ⟨3544010,3824752⟩,
  ⟨3543944,3824691⟩,
  ⟨3543878,3824630⟩
]

theorem screenA175400Block08032_08064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08032 screenA175400Boundary08064 screenA175400Rows08032_08064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8032 screenA175400Rows08032_08064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08064_08096 : List CellEndpoint := [
  ⟨3543812,3824569⟩,
  ⟨3543746,3824508⟩,
  ⟨3543680,3824447⟩,
  ⟨3543615,3824386⟩,
  ⟨3543549,3824325⟩,
  ⟨3543483,3824264⟩,
  ⟨3543417,3824203⟩,
  ⟨3543351,3824141⟩,
  ⟨3543285,3824080⟩,
  ⟨3543219,3824019⟩,
  ⟨3543153,3823958⟩,
  ⟨3543087,3823897⟩,
  ⟨3543022,3823836⟩,
  ⟨3542956,3823775⟩,
  ⟨3542890,3823714⟩,
  ⟨3542824,3823653⟩,
  ⟨3542758,3823592⟩,
  ⟨3542692,3823531⟩,
  ⟨3542627,3823470⟩,
  ⟨3542561,3823409⟩,
  ⟨3542495,3823348⟩,
  ⟨3542429,3823287⟩,
  ⟨3542363,3823226⟩,
  ⟨3542298,3823165⟩,
  ⟨3542232,3823104⟩,
  ⟨3542166,3823043⟩,
  ⟨3542100,3822983⟩,
  ⟨3542035,3822922⟩,
  ⟨3541969,3822861⟩,
  ⟨3541903,3822800⟩,
  ⟨3541837,3822739⟩,
  ⟨3541772,3822678⟩
]

theorem screenA175400Block08064_08096 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08064 screenA175400Boundary08096 screenA175400Rows08064_08096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8064 screenA175400Rows08064_08096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08096_08128 : List CellEndpoint := [
  ⟨3541706,3822617⟩,
  ⟨3541640,3822556⟩,
  ⟨3541575,3822495⟩,
  ⟨3541509,3822434⟩,
  ⟨3541443,3822374⟩,
  ⟨3541377,3822313⟩,
  ⟨3541312,3822252⟩,
  ⟨3541246,3822191⟩,
  ⟨3541180,3822130⟩,
  ⟨3541115,3822069⟩,
  ⟨3541049,3822008⟩,
  ⟨3540984,3821948⟩,
  ⟨3540918,3821887⟩,
  ⟨3540852,3821826⟩,
  ⟨3540787,3821765⟩,
  ⟨3540721,3821704⟩,
  ⟨3540655,3821644⟩,
  ⟨3540590,3821583⟩,
  ⟨3540524,3821522⟩,
  ⟨3540459,3821461⟩,
  ⟨3540393,3821401⟩,
  ⟨3540328,3821340⟩,
  ⟨3540262,3821279⟩,
  ⟨3540196,3821218⟩,
  ⟨3540131,3821158⟩,
  ⟨3540065,3821097⟩,
  ⟨3540000,3821036⟩,
  ⟨3539934,3820975⟩,
  ⟨3539869,3820915⟩,
  ⟨3539803,3820854⟩,
  ⟨3539738,3820793⟩,
  ⟨3539672,3820733⟩
]

theorem screenA175400Block08096_08128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08096 screenA175400Boundary08128 screenA175400Rows08096_08128 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8096 screenA175400Rows08096_08128 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08128_08160 : List CellEndpoint := [
  ⟨3539607,3820672⟩,
  ⟨3539541,3820611⟩,
  ⟨3539476,3820550⟩,
  ⟨3539410,3820490⟩,
  ⟨3539345,3820429⟩,
  ⟨3539279,3820369⟩,
  ⟨3539214,3820308⟩,
  ⟨3539148,3820247⟩,
  ⟨3539083,3820187⟩,
  ⟨3539018,3820126⟩,
  ⟨3538952,3820065⟩,
  ⟨3538887,3820005⟩,
  ⟨3538821,3819944⟩,
  ⟨3538756,3819884⟩,
  ⟨3538690,3819823⟩,
  ⟨3538625,3819762⟩,
  ⟨3538560,3819702⟩,
  ⟨3538494,3819641⟩,
  ⟨3538429,3819581⟩,
  ⟨3538364,3819520⟩,
  ⟨3538298,3819460⟩,
  ⟨3538233,3819399⟩,
  ⟨3538167,3819338⟩,
  ⟨3538102,3819278⟩,
  ⟨3538037,3819217⟩,
  ⟨3537971,3819157⟩,
  ⟨3537906,3819096⟩,
  ⟨3537841,3819036⟩,
  ⟨3537775,3818975⟩,
  ⟨3537710,3818915⟩,
  ⟨3537645,3818854⟩,
  ⟨3537580,3818794⟩
]

theorem screenA175400Block08128_08160 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08128 screenA175400Boundary08160 screenA175400Rows08128_08160 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8128 screenA175400Rows08128_08160 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows08160_08192 : List CellEndpoint := [
  ⟨3537514,3818733⟩,
  ⟨3537449,3818673⟩,
  ⟨3537384,3818612⟩,
  ⟨3537318,3818552⟩,
  ⟨3537253,3818492⟩,
  ⟨3537188,3818431⟩,
  ⟨3537123,3818371⟩,
  ⟨3537057,3818310⟩,
  ⟨3536992,3818250⟩,
  ⟨3536927,3818189⟩,
  ⟨3536862,3818129⟩,
  ⟨3536796,3818069⟩,
  ⟨3536731,3818008⟩,
  ⟨3536666,3817948⟩,
  ⟨3536601,3817887⟩,
  ⟨3536536,3817827⟩,
  ⟨3536470,3817767⟩,
  ⟨3536405,3817706⟩,
  ⟨3536340,3817646⟩,
  ⟨3536275,3817586⟩,
  ⟨3536210,3817525⟩,
  ⟨3536145,3817465⟩,
  ⟨3536079,3817405⟩,
  ⟨3536014,3817344⟩,
  ⟨3535949,3817284⟩,
  ⟨3535884,3817224⟩,
  ⟨3535819,3817163⟩,
  ⟨3535754,3817103⟩,
  ⟨3535689,3817043⟩,
  ⟨3535624,3816982⟩,
  ⟨3535558,3816922⟩,
  ⟨3535493,3816862⟩
]

theorem screenA175400Block08160_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08160 screenA175400Boundary08192 screenA175400Rows08160_08192 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 8160 screenA175400Rows08160_08192 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows07680_07744 : List CellEndpoint := screenA175400Rows07680_07712++screenA175400Rows07712_07744
theorem screenA175400Block07680_07744 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07680 screenA175400Boundary07744 screenA175400Rows07680_07744 :=
  screenA175400Block07680_07712.append screenA175400Block07712_07744

def screenA175400Rows07744_07808 : List CellEndpoint := screenA175400Rows07744_07776++screenA175400Rows07776_07808
theorem screenA175400Block07744_07808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07744 screenA175400Boundary07808 screenA175400Rows07744_07808 :=
  screenA175400Block07744_07776.append screenA175400Block07776_07808

def screenA175400Rows07680_07808 : List CellEndpoint := screenA175400Rows07680_07744++screenA175400Rows07744_07808
theorem screenA175400Block07680_07808 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07680 screenA175400Boundary07808 screenA175400Rows07680_07808 :=
  screenA175400Block07680_07744.append screenA175400Block07744_07808

def screenA175400Rows07808_07872 : List CellEndpoint := screenA175400Rows07808_07840++screenA175400Rows07840_07872
theorem screenA175400Block07808_07872 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07808 screenA175400Boundary07872 screenA175400Rows07808_07872 :=
  screenA175400Block07808_07840.append screenA175400Block07840_07872

def screenA175400Rows07872_07936 : List CellEndpoint := screenA175400Rows07872_07904++screenA175400Rows07904_07936
theorem screenA175400Block07872_07936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07872 screenA175400Boundary07936 screenA175400Rows07872_07936 :=
  screenA175400Block07872_07904.append screenA175400Block07904_07936

def screenA175400Rows07808_07936 : List CellEndpoint := screenA175400Rows07808_07872++screenA175400Rows07872_07936
theorem screenA175400Block07808_07936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07808 screenA175400Boundary07936 screenA175400Rows07808_07936 :=
  screenA175400Block07808_07872.append screenA175400Block07872_07936

def screenA175400Rows07680_07936 : List CellEndpoint := screenA175400Rows07680_07808++screenA175400Rows07808_07936
theorem screenA175400Block07680_07936 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07680 screenA175400Boundary07936 screenA175400Rows07680_07936 :=
  screenA175400Block07680_07808.append screenA175400Block07808_07936

def screenA175400Rows07936_08000 : List CellEndpoint := screenA175400Rows07936_07968++screenA175400Rows07968_08000
theorem screenA175400Block07936_08000 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07936 screenA175400Boundary08000 screenA175400Rows07936_08000 :=
  screenA175400Block07936_07968.append screenA175400Block07968_08000

def screenA175400Rows08000_08064 : List CellEndpoint := screenA175400Rows08000_08032++screenA175400Rows08032_08064
theorem screenA175400Block08000_08064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08000 screenA175400Boundary08064 screenA175400Rows08000_08064 :=
  screenA175400Block08000_08032.append screenA175400Block08032_08064

def screenA175400Rows07936_08064 : List CellEndpoint := screenA175400Rows07936_08000++screenA175400Rows08000_08064
theorem screenA175400Block07936_08064 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07936 screenA175400Boundary08064 screenA175400Rows07936_08064 :=
  screenA175400Block07936_08000.append screenA175400Block08000_08064

def screenA175400Rows08064_08128 : List CellEndpoint := screenA175400Rows08064_08096++screenA175400Rows08096_08128
theorem screenA175400Block08064_08128 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08064 screenA175400Boundary08128 screenA175400Rows08064_08128 :=
  screenA175400Block08064_08096.append screenA175400Block08096_08128

def screenA175400Rows08128_08192 : List CellEndpoint := screenA175400Rows08128_08160++screenA175400Rows08160_08192
theorem screenA175400Block08128_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08128 screenA175400Boundary08192 screenA175400Rows08128_08192 :=
  screenA175400Block08128_08160.append screenA175400Block08160_08192

def screenA175400Rows08064_08192 : List CellEndpoint := screenA175400Rows08064_08128++screenA175400Rows08128_08192
theorem screenA175400Block08064_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary08064 screenA175400Boundary08192 screenA175400Rows08064_08192 :=
  screenA175400Block08064_08128.append screenA175400Block08128_08192

def screenA175400Rows07936_08192 : List CellEndpoint := screenA175400Rows07936_08064++screenA175400Rows08064_08192
theorem screenA175400Block07936_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07936 screenA175400Boundary08192 screenA175400Rows07936_08192 :=
  screenA175400Block07936_08064.append screenA175400Block08064_08192

def screenA175400Rows07680_08192 : List CellEndpoint := screenA175400Rows07680_07936++screenA175400Rows07936_08192
theorem screenA175400Block07680_08192 : GridCertificateBlock screenA175400Parameters screenA175400Boundary07680 screenA175400Boundary08192 screenA175400Rows07680_08192 :=
  screenA175400Block07680_07936.append screenA175400Block07936_08192

end V8.RealModel.ScreenGrid
