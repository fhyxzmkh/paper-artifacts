import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows09472_09504 : List CellEndpoint := [
  ⟨3576887,3855846⟩,
  ⟨3576831,3855794⟩,
  ⟨3576775,3855743⟩,
  ⟨3576719,3855691⟩,
  ⟨3576663,3855640⟩,
  ⟨3576607,3855588⟩,
  ⟨3576552,3855536⟩,
  ⟨3576496,3855485⟩,
  ⟨3576440,3855433⟩,
  ⟨3576384,3855381⟩,
  ⟨3576328,3855330⟩,
  ⟨3576272,3855278⟩,
  ⟨3576216,3855227⟩,
  ⟨3576161,3855175⟩,
  ⟨3576105,3855124⟩,
  ⟨3576049,3855072⟩,
  ⟨3575993,3855020⟩,
  ⟨3575937,3854969⟩,
  ⟨3575881,3854917⟩,
  ⟨3575826,3854866⟩,
  ⟨3575770,3854814⟩,
  ⟨3575714,3854763⟩,
  ⟨3575658,3854711⟩,
  ⟨3575602,3854659⟩,
  ⟨3575547,3854608⟩,
  ⟨3575491,3854556⟩,
  ⟨3575435,3854505⟩,
  ⟨3575379,3854453⟩,
  ⟨3575323,3854402⟩,
  ⟨3575268,3854350⟩,
  ⟨3575212,3854299⟩,
  ⟨3575156,3854247⟩
]

theorem screenA268900Block09472_09504 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09472 screenA268900Boundary09504 screenA268900Rows09472_09504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9472 screenA268900Rows09472_09504 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09504_09536 : List CellEndpoint := [
  ⟨3575100,3854196⟩,
  ⟨3575045,3854144⟩,
  ⟨3574989,3854093⟩,
  ⟨3574933,3854041⟩,
  ⟨3574877,3853990⟩,
  ⟨3574822,3853938⟩,
  ⟨3574766,3853887⟩,
  ⟨3574710,3853836⟩,
  ⟨3574654,3853784⟩,
  ⟨3574599,3853733⟩,
  ⟨3574543,3853681⟩,
  ⟨3574487,3853630⟩,
  ⟨3574432,3853578⟩,
  ⟨3574376,3853527⟩,
  ⟨3574320,3853475⟩,
  ⟨3574265,3853424⟩,
  ⟨3574209,3853373⟩,
  ⟨3574153,3853321⟩,
  ⟨3574097,3853270⟩,
  ⟨3574042,3853218⟩,
  ⟨3573986,3853167⟩,
  ⟨3573930,3853116⟩,
  ⟨3573875,3853064⟩,
  ⟨3573819,3853013⟩,
  ⟨3573764,3852961⟩,
  ⟨3573708,3852910⟩,
  ⟨3573652,3852859⟩,
  ⟨3573597,3852807⟩,
  ⟨3573541,3852756⟩,
  ⟨3573485,3852705⟩,
  ⟨3573430,3852653⟩,
  ⟨3573374,3852602⟩
]

theorem screenA268900Block09504_09536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09504 screenA268900Boundary09536 screenA268900Rows09504_09536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9504 screenA268900Rows09504_09536 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09536_09568 : List CellEndpoint := [
  ⟨3573319,3852551⟩,
  ⟨3573263,3852499⟩,
  ⟨3573207,3852448⟩,
  ⟨3573152,3852397⟩,
  ⟨3573096,3852345⟩,
  ⟨3573041,3852294⟩,
  ⟨3572985,3852243⟩,
  ⟨3572929,3852191⟩,
  ⟨3572874,3852140⟩,
  ⟨3572818,3852089⟩,
  ⟨3572763,3852037⟩,
  ⟨3572707,3851986⟩,
  ⟨3572652,3851935⟩,
  ⟨3572596,3851884⟩,
  ⟨3572540,3851832⟩,
  ⟨3572485,3851781⟩,
  ⟨3572429,3851730⟩,
  ⟨3572374,3851679⟩,
  ⟨3572318,3851627⟩,
  ⟨3572263,3851576⟩,
  ⟨3572207,3851525⟩,
  ⟨3572152,3851474⟩,
  ⟨3572096,3851422⟩,
  ⟨3572041,3851371⟩,
  ⟨3571985,3851320⟩,
  ⟨3571930,3851269⟩,
  ⟨3571874,3851217⟩,
  ⟨3571819,3851166⟩,
  ⟨3571763,3851115⟩,
  ⟨3571708,3851064⟩,
  ⟨3571652,3851013⟩,
  ⟨3571597,3850961⟩
]

theorem screenA268900Block09536_09568 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09536 screenA268900Boundary09568 screenA268900Rows09536_09568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9536 screenA268900Rows09536_09568 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09568_09600 : List CellEndpoint := [
  ⟨3571541,3850910⟩,
  ⟨3571486,3850859⟩,
  ⟨3571430,3850808⟩,
  ⟨3571375,3850757⟩,
  ⟨3571320,3850705⟩,
  ⟨3571264,3850654⟩,
  ⟨3571209,3850603⟩,
  ⟨3571153,3850552⟩,
  ⟨3571098,3850501⟩,
  ⟨3571042,3850450⟩,
  ⟨3570987,3850399⟩,
  ⟨3570932,3850347⟩,
  ⟨3570876,3850296⟩,
  ⟨3570821,3850245⟩,
  ⟨3570765,3850194⟩,
  ⟨3570710,3850143⟩,
  ⟨3570655,3850092⟩,
  ⟨3570599,3850041⟩,
  ⟨3570544,3849990⟩,
  ⟨3570489,3849938⟩,
  ⟨3570433,3849887⟩,
  ⟨3570378,3849836⟩,
  ⟨3570322,3849785⟩,
  ⟨3570267,3849734⟩,
  ⟨3570212,3849683⟩,
  ⟨3570156,3849632⟩,
  ⟨3570101,3849581⟩,
  ⟨3570046,3849530⟩,
  ⟨3569990,3849479⟩,
  ⟨3569935,3849428⟩,
  ⟨3569880,3849377⟩,
  ⟨3569825,3849326⟩
]

theorem screenA268900Block09568_09600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09568 screenA268900Boundary09600 screenA268900Rows09568_09600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9568 screenA268900Rows09568_09600 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09600_09632 : List CellEndpoint := [
  ⟨3569769,3849275⟩,
  ⟨3569714,3849224⟩,
  ⟨3569659,3849173⟩,
  ⟨3569603,3849122⟩,
  ⟨3569548,3849071⟩,
  ⟨3569493,3849019⟩,
  ⟨3569438,3848968⟩,
  ⟨3569382,3848917⟩,
  ⟨3569327,3848866⟩,
  ⟨3569272,3848815⟩,
  ⟨3569216,3848764⟩,
  ⟨3569161,3848714⟩,
  ⟨3569106,3848663⟩,
  ⟨3569051,3848612⟩,
  ⟨3568995,3848561⟩,
  ⟨3568940,3848510⟩,
  ⟨3568885,3848459⟩,
  ⟨3568830,3848408⟩,
  ⟨3568775,3848357⟩,
  ⟨3568719,3848306⟩,
  ⟨3568664,3848255⟩,
  ⟨3568609,3848204⟩,
  ⟨3568554,3848153⟩,
  ⟨3568499,3848102⟩,
  ⟨3568443,3848051⟩,
  ⟨3568388,3848000⟩,
  ⟨3568333,3847949⟩,
  ⟨3568278,3847898⟩,
  ⟨3568223,3847847⟩,
  ⟨3568168,3847797⟩,
  ⟨3568112,3847746⟩,
  ⟨3568057,3847695⟩
]

theorem screenA268900Block09600_09632 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09600 screenA268900Boundary09632 screenA268900Rows09600_09632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9600 screenA268900Rows09600_09632 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09632_09664 : List CellEndpoint := [
  ⟨3568002,3847644⟩,
  ⟨3567947,3847593⟩,
  ⟨3567892,3847542⟩,
  ⟨3567837,3847491⟩,
  ⟨3567782,3847440⟩,
  ⟨3567726,3847390⟩,
  ⟨3567671,3847339⟩,
  ⟨3567616,3847288⟩,
  ⟨3567561,3847237⟩,
  ⟨3567506,3847186⟩,
  ⟨3567451,3847135⟩,
  ⟨3567396,3847084⟩,
  ⟨3567341,3847034⟩,
  ⟨3567285,3846983⟩,
  ⟨3567230,3846932⟩,
  ⟨3567175,3846881⟩,
  ⟨3567120,3846830⟩,
  ⟨3567065,3846780⟩,
  ⟨3567010,3846729⟩,
  ⟨3566955,3846678⟩,
  ⟨3566900,3846627⟩,
  ⟨3566845,3846576⟩,
  ⟨3566790,3846526⟩,
  ⟨3566735,3846475⟩,
  ⟨3566680,3846424⟩,
  ⟨3566625,3846373⟩,
  ⟨3566570,3846322⟩,
  ⟨3566515,3846272⟩,
  ⟨3566460,3846221⟩,
  ⟨3566404,3846170⟩,
  ⟨3566349,3846119⟩,
  ⟨3566294,3846069⟩
]

theorem screenA268900Block09632_09664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09632 screenA268900Boundary09664 screenA268900Rows09632_09664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9632 screenA268900Rows09632_09664 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09664_09696 : List CellEndpoint := [
  ⟨3566239,3846018⟩,
  ⟨3566184,3845967⟩,
  ⟨3566129,3845916⟩,
  ⟨3566074,3845866⟩,
  ⟨3566019,3845815⟩,
  ⟨3565964,3845764⟩,
  ⟨3565909,3845714⟩,
  ⟨3565854,3845663⟩,
  ⟨3565799,3845612⟩,
  ⟨3565745,3845562⟩,
  ⟨3565690,3845511⟩,
  ⟨3565635,3845460⟩,
  ⟨3565580,3845409⟩,
  ⟨3565525,3845359⟩,
  ⟨3565470,3845308⟩,
  ⟨3565415,3845257⟩,
  ⟨3565360,3845207⟩,
  ⟨3565305,3845156⟩,
  ⟨3565250,3845105⟩,
  ⟨3565195,3845055⟩,
  ⟨3565140,3845004⟩,
  ⟨3565085,3844954⟩,
  ⟨3565030,3844903⟩,
  ⟨3564975,3844852⟩,
  ⟨3564920,3844802⟩,
  ⟨3564866,3844751⟩,
  ⟨3564811,3844700⟩,
  ⟨3564756,3844650⟩,
  ⟨3564701,3844599⟩,
  ⟨3564646,3844549⟩,
  ⟨3564591,3844498⟩,
  ⟨3564536,3844447⟩
]

theorem screenA268900Block09664_09696 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09664 screenA268900Boundary09696 screenA268900Rows09664_09696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9664 screenA268900Rows09664_09696 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09696_09728 : List CellEndpoint := [
  ⟨3564481,3844397⟩,
  ⟨3564427,3844346⟩,
  ⟨3564372,3844296⟩,
  ⟨3564317,3844245⟩,
  ⟨3564262,3844194⟩,
  ⟨3564207,3844144⟩,
  ⟨3564152,3844093⟩,
  ⟨3564098,3844043⟩,
  ⟨3564043,3843992⟩,
  ⟨3563988,3843942⟩,
  ⟨3563933,3843891⟩,
  ⟨3563878,3843841⟩,
  ⟨3563823,3843790⟩,
  ⟨3563769,3843740⟩,
  ⟨3563714,3843689⟩,
  ⟨3563659,3843638⟩,
  ⟨3563604,3843588⟩,
  ⟨3563549,3843537⟩,
  ⟨3563495,3843487⟩,
  ⟨3563440,3843436⟩,
  ⟨3563385,3843386⟩,
  ⟨3563330,3843335⟩,
  ⟨3563276,3843285⟩,
  ⟨3563221,3843234⟩,
  ⟨3563166,3843184⟩,
  ⟨3563111,3843134⟩,
  ⟨3563057,3843083⟩,
  ⟨3563002,3843033⟩,
  ⟨3562947,3842982⟩,
  ⟨3562892,3842932⟩,
  ⟨3562838,3842881⟩,
  ⟨3562783,3842831⟩
]

theorem screenA268900Block09696_09728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09696 screenA268900Boundary09728 screenA268900Rows09696_09728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9696 screenA268900Rows09696_09728 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09472_09536 : List CellEndpoint := screenA268900Rows09472_09504++screenA268900Rows09504_09536
theorem screenA268900Block09472_09536 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09472 screenA268900Boundary09536 screenA268900Rows09472_09536 :=
  screenA268900Block09472_09504.append screenA268900Block09504_09536

def screenA268900Rows09536_09600 : List CellEndpoint := screenA268900Rows09536_09568++screenA268900Rows09568_09600
theorem screenA268900Block09536_09600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09536 screenA268900Boundary09600 screenA268900Rows09536_09600 :=
  screenA268900Block09536_09568.append screenA268900Block09568_09600

def screenA268900Rows09472_09600 : List CellEndpoint := screenA268900Rows09472_09536++screenA268900Rows09536_09600
theorem screenA268900Block09472_09600 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09472 screenA268900Boundary09600 screenA268900Rows09472_09600 :=
  screenA268900Block09472_09536.append screenA268900Block09536_09600

def screenA268900Rows09600_09664 : List CellEndpoint := screenA268900Rows09600_09632++screenA268900Rows09632_09664
theorem screenA268900Block09600_09664 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09600 screenA268900Boundary09664 screenA268900Rows09600_09664 :=
  screenA268900Block09600_09632.append screenA268900Block09632_09664

def screenA268900Rows09664_09728 : List CellEndpoint := screenA268900Rows09664_09696++screenA268900Rows09696_09728
theorem screenA268900Block09664_09728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09664 screenA268900Boundary09728 screenA268900Rows09664_09728 :=
  screenA268900Block09664_09696.append screenA268900Block09696_09728

def screenA268900Rows09600_09728 : List CellEndpoint := screenA268900Rows09600_09664++screenA268900Rows09664_09728
theorem screenA268900Block09600_09728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09600 screenA268900Boundary09728 screenA268900Rows09600_09728 :=
  screenA268900Block09600_09664.append screenA268900Block09664_09728

def screenA268900Rows09472_09728 : List CellEndpoint := screenA268900Rows09472_09600++screenA268900Rows09600_09728
theorem screenA268900Block09472_09728 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09472 screenA268900Boundary09728 screenA268900Rows09472_09728 :=
  screenA268900Block09472_09600.append screenA268900Block09600_09728

end V8.RealModel.ScreenGrid
