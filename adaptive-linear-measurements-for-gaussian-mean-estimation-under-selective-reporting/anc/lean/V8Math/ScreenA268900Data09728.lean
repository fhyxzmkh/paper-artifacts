import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows09728_09760 : List CellEndpoint := [
  ⟨3562728,3842780⟩,
  ⟨3562674,3842730⟩,
  ⟨3562619,3842679⟩,
  ⟨3562564,3842629⟩,
  ⟨3562510,3842579⟩,
  ⟨3562455,3842528⟩,
  ⟨3562400,3842478⟩,
  ⟨3562345,3842427⟩,
  ⟨3562291,3842377⟩,
  ⟨3562236,3842327⟩,
  ⟨3562181,3842276⟩,
  ⟨3562127,3842226⟩,
  ⟨3562072,3842175⟩,
  ⟨3562018,3842125⟩,
  ⟨3561963,3842075⟩,
  ⟨3561908,3842024⟩,
  ⟨3561854,3841974⟩,
  ⟨3561799,3841924⟩,
  ⟨3561744,3841873⟩,
  ⟨3561690,3841823⟩,
  ⟨3561635,3841772⟩,
  ⟨3561581,3841722⟩,
  ⟨3561526,3841672⟩,
  ⟨3561471,3841621⟩,
  ⟨3561417,3841571⟩,
  ⟨3561362,3841521⟩,
  ⟨3561308,3841470⟩,
  ⟨3561253,3841420⟩,
  ⟨3561198,3841370⟩,
  ⟨3561144,3841319⟩,
  ⟨3561089,3841269⟩,
  ⟨3561035,3841219⟩
]

theorem screenA268900Block09728_09760 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09728 screenA268900Boundary09760 screenA268900Rows09728_09760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9728 screenA268900Rows09728_09760 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09760_09792 : List CellEndpoint := [
  ⟨3560980,3841169⟩,
  ⟨3560925,3841118⟩,
  ⟨3560871,3841068⟩,
  ⟨3560816,3841018⟩,
  ⟨3560762,3840967⟩,
  ⟨3560707,3840917⟩,
  ⟨3560653,3840867⟩,
  ⟨3560598,3840817⟩,
  ⟨3560544,3840766⟩,
  ⟨3560489,3840716⟩,
  ⟨3560435,3840666⟩,
  ⟨3560380,3840616⟩,
  ⟨3560326,3840565⟩,
  ⟨3560271,3840515⟩,
  ⟨3560217,3840465⟩,
  ⟨3560162,3840415⟩,
  ⟨3560107,3840364⟩,
  ⟨3560053,3840314⟩,
  ⟨3559998,3840264⟩,
  ⟨3559944,3840214⟩,
  ⟨3559890,3840164⟩,
  ⟨3559835,3840113⟩,
  ⟨3559781,3840063⟩,
  ⟨3559726,3840013⟩,
  ⟨3559672,3839963⟩,
  ⟨3559617,3839913⟩,
  ⟨3559563,3839862⟩,
  ⟨3559508,3839812⟩,
  ⟨3559454,3839762⟩,
  ⟨3559399,3839712⟩,
  ⟨3559345,3839662⟩,
  ⟨3559290,3839612⟩
]

theorem screenA268900Block09760_09792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09760 screenA268900Boundary09792 screenA268900Rows09760_09792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9760 screenA268900Rows09760_09792 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09792_09824 : List CellEndpoint := [
  ⟨3559236,3839562⟩,
  ⟨3559182,3839511⟩,
  ⟨3559127,3839461⟩,
  ⟨3559073,3839411⟩,
  ⟨3559018,3839361⟩,
  ⟨3558964,3839311⟩,
  ⟨3558910,3839261⟩,
  ⟨3558855,3839211⟩,
  ⟨3558801,3839160⟩,
  ⟨3558746,3839110⟩,
  ⟨3558692,3839060⟩,
  ⟨3558638,3839010⟩,
  ⟨3558583,3838960⟩,
  ⟨3558529,3838910⟩,
  ⟨3558474,3838860⟩,
  ⟨3558420,3838810⟩,
  ⟨3558366,3838760⟩,
  ⟨3558311,3838710⟩,
  ⟨3558257,3838660⟩,
  ⟨3558203,3838610⟩,
  ⟨3558148,3838559⟩,
  ⟨3558094,3838509⟩,
  ⟨3558040,3838459⟩,
  ⟨3557985,3838409⟩,
  ⟨3557931,3838359⟩,
  ⟨3557877,3838309⟩,
  ⟨3557822,3838259⟩,
  ⟨3557768,3838209⟩,
  ⟨3557714,3838159⟩,
  ⟨3557660,3838109⟩,
  ⟨3557605,3838059⟩,
  ⟨3557551,3838009⟩
]

theorem screenA268900Block09792_09824 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09792 screenA268900Boundary09824 screenA268900Rows09792_09824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9792 screenA268900Rows09792_09824 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09824_09856 : List CellEndpoint := [
  ⟨3557497,3837959⟩,
  ⟨3557442,3837909⟩,
  ⟨3557388,3837859⟩,
  ⟨3557334,3837809⟩,
  ⟨3557280,3837759⟩,
  ⟨3557225,3837709⟩,
  ⟨3557171,3837659⟩,
  ⟨3557117,3837609⟩,
  ⟨3557063,3837559⟩,
  ⟨3557008,3837509⟩,
  ⟨3556954,3837459⟩,
  ⟨3556900,3837409⟩,
  ⟨3556846,3837359⟩,
  ⟨3556792,3837309⟩,
  ⟨3556737,3837259⟩,
  ⟨3556683,3837210⟩,
  ⟨3556629,3837160⟩,
  ⟨3556575,3837110⟩,
  ⟨3556521,3837060⟩,
  ⟨3556466,3837010⟩,
  ⟨3556412,3836960⟩,
  ⟨3556358,3836910⟩,
  ⟨3556304,3836860⟩,
  ⟨3556250,3836810⟩,
  ⟨3556195,3836760⟩,
  ⟨3556141,3836710⟩,
  ⟨3556087,3836661⟩,
  ⟨3556033,3836611⟩,
  ⟨3555979,3836561⟩,
  ⟨3555925,3836511⟩,
  ⟨3555871,3836461⟩,
  ⟨3555816,3836411⟩
]

theorem screenA268900Block09824_09856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09824 screenA268900Boundary09856 screenA268900Rows09824_09856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9824 screenA268900Rows09824_09856 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09856_09888 : List CellEndpoint := [
  ⟨3555762,3836361⟩,
  ⟨3555708,3836311⟩,
  ⟨3555654,3836262⟩,
  ⟨3555600,3836212⟩,
  ⟨3555546,3836162⟩,
  ⟨3555492,3836112⟩,
  ⟨3555438,3836062⟩,
  ⟨3555383,3836012⟩,
  ⟨3555329,3835963⟩,
  ⟨3555275,3835913⟩,
  ⟨3555221,3835863⟩,
  ⟨3555167,3835813⟩,
  ⟨3555113,3835763⟩,
  ⟨3555059,3835713⟩,
  ⟨3555005,3835664⟩,
  ⟨3554951,3835614⟩,
  ⟨3554897,3835564⟩,
  ⟨3554843,3835514⟩,
  ⟨3554789,3835465⟩,
  ⟨3554735,3835415⟩,
  ⟨3554680,3835365⟩,
  ⟨3554626,3835315⟩,
  ⟨3554572,3835265⟩,
  ⟨3554518,3835216⟩,
  ⟨3554464,3835166⟩,
  ⟨3554410,3835116⟩,
  ⟨3554356,3835066⟩,
  ⟨3554302,3835017⟩,
  ⟨3554248,3834967⟩,
  ⟨3554194,3834917⟩,
  ⟨3554140,3834867⟩,
  ⟨3554086,3834818⟩
]

theorem screenA268900Block09856_09888 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09856 screenA268900Boundary09888 screenA268900Rows09856_09888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9856 screenA268900Rows09856_09888 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09888_09920 : List CellEndpoint := [
  ⟨3554032,3834768⟩,
  ⟨3553978,3834718⟩,
  ⟨3553924,3834669⟩,
  ⟨3553870,3834619⟩,
  ⟨3553816,3834569⟩,
  ⟨3553762,3834520⟩,
  ⟨3553708,3834470⟩,
  ⟨3553654,3834420⟩,
  ⟨3553600,3834370⟩,
  ⟨3553546,3834321⟩,
  ⟨3553492,3834271⟩,
  ⟨3553438,3834221⟩,
  ⟨3553384,3834172⟩,
  ⟨3553331,3834122⟩,
  ⟨3553277,3834072⟩,
  ⟨3553223,3834023⟩,
  ⟨3553169,3833973⟩,
  ⟨3553115,3833923⟩,
  ⟨3553061,3833874⟩,
  ⟨3553007,3833824⟩,
  ⟨3552953,3833775⟩,
  ⟨3552899,3833725⟩,
  ⟨3552845,3833675⟩,
  ⟨3552791,3833626⟩,
  ⟨3552737,3833576⟩,
  ⟨3552684,3833527⟩,
  ⟨3552630,3833477⟩,
  ⟨3552576,3833427⟩,
  ⟨3552522,3833378⟩,
  ⟨3552468,3833328⟩,
  ⟨3552414,3833279⟩,
  ⟨3552360,3833229⟩
]

theorem screenA268900Block09888_09920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09888 screenA268900Boundary09920 screenA268900Rows09888_09920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9888 screenA268900Rows09888_09920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09920_09952 : List CellEndpoint := [
  ⟨3552306,3833179⟩,
  ⟨3552253,3833130⟩,
  ⟨3552199,3833080⟩,
  ⟨3552145,3833031⟩,
  ⟨3552091,3832981⟩,
  ⟨3552037,3832932⟩,
  ⟨3551983,3832882⟩,
  ⟨3551930,3832832⟩,
  ⟨3551876,3832783⟩,
  ⟨3551822,3832733⟩,
  ⟨3551768,3832684⟩,
  ⟨3551714,3832634⟩,
  ⟨3551660,3832585⟩,
  ⟨3551607,3832535⟩,
  ⟨3551553,3832486⟩,
  ⟨3551499,3832436⟩,
  ⟨3551445,3832387⟩,
  ⟨3551391,3832337⟩,
  ⟨3551338,3832288⟩,
  ⟨3551284,3832238⟩,
  ⟨3551230,3832189⟩,
  ⟨3551176,3832139⟩,
  ⟨3551123,3832090⟩,
  ⟨3551069,3832040⟩,
  ⟨3551015,3831991⟩,
  ⟨3550961,3831941⟩,
  ⟨3550908,3831892⟩,
  ⟨3550854,3831842⟩,
  ⟨3550800,3831793⟩,
  ⟨3550746,3831744⟩,
  ⟨3550693,3831694⟩,
  ⟨3550639,3831645⟩
]

theorem screenA268900Block09920_09952 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09920 screenA268900Boundary09952 screenA268900Rows09920_09952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9920 screenA268900Rows09920_09952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09952_09984 : List CellEndpoint := [
  ⟨3550585,3831595⟩,
  ⟨3550532,3831546⟩,
  ⟨3550478,3831496⟩,
  ⟨3550424,3831447⟩,
  ⟨3550371,3831398⟩,
  ⟨3550317,3831348⟩,
  ⟨3550263,3831299⟩,
  ⟨3550209,3831249⟩,
  ⟨3550156,3831200⟩,
  ⟨3550102,3831151⟩,
  ⟨3550048,3831101⟩,
  ⟨3549995,3831052⟩,
  ⟨3549941,3831002⟩,
  ⟨3549887,3830953⟩,
  ⟨3549834,3830904⟩,
  ⟨3549780,3830854⟩,
  ⟨3549727,3830805⟩,
  ⟨3549673,3830755⟩,
  ⟨3549619,3830706⟩,
  ⟨3549566,3830657⟩,
  ⟨3549512,3830607⟩,
  ⟨3549458,3830558⟩,
  ⟨3549405,3830509⟩,
  ⟨3549351,3830459⟩,
  ⟨3549298,3830410⟩,
  ⟨3549244,3830361⟩,
  ⟨3549190,3830311⟩,
  ⟨3549137,3830262⟩,
  ⟨3549083,3830213⟩,
  ⟨3549030,3830163⟩,
  ⟨3548976,3830114⟩,
  ⟨3548922,3830065⟩
]

theorem screenA268900Block09952_09984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09952 screenA268900Boundary09984 screenA268900Rows09952_09984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9952 screenA268900Rows09952_09984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09728_09792 : List CellEndpoint := screenA268900Rows09728_09760++screenA268900Rows09760_09792
theorem screenA268900Block09728_09792 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09728 screenA268900Boundary09792 screenA268900Rows09728_09792 :=
  screenA268900Block09728_09760.append screenA268900Block09760_09792

def screenA268900Rows09792_09856 : List CellEndpoint := screenA268900Rows09792_09824++screenA268900Rows09824_09856
theorem screenA268900Block09792_09856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09792 screenA268900Boundary09856 screenA268900Rows09792_09856 :=
  screenA268900Block09792_09824.append screenA268900Block09824_09856

def screenA268900Rows09728_09856 : List CellEndpoint := screenA268900Rows09728_09792++screenA268900Rows09792_09856
theorem screenA268900Block09728_09856 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09728 screenA268900Boundary09856 screenA268900Rows09728_09856 :=
  screenA268900Block09728_09792.append screenA268900Block09792_09856

def screenA268900Rows09856_09920 : List CellEndpoint := screenA268900Rows09856_09888++screenA268900Rows09888_09920
theorem screenA268900Block09856_09920 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09856 screenA268900Boundary09920 screenA268900Rows09856_09920 :=
  screenA268900Block09856_09888.append screenA268900Block09888_09920

def screenA268900Rows09920_09984 : List CellEndpoint := screenA268900Rows09920_09952++screenA268900Rows09952_09984
theorem screenA268900Block09920_09984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09920 screenA268900Boundary09984 screenA268900Rows09920_09984 :=
  screenA268900Block09920_09952.append screenA268900Block09952_09984

def screenA268900Rows09856_09984 : List CellEndpoint := screenA268900Rows09856_09920++screenA268900Rows09920_09984
theorem screenA268900Block09856_09984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09856 screenA268900Boundary09984 screenA268900Rows09856_09984 :=
  screenA268900Block09856_09920.append screenA268900Block09920_09984

def screenA268900Rows09728_09984 : List CellEndpoint := screenA268900Rows09728_09856++screenA268900Rows09856_09984
theorem screenA268900Block09728_09984 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09728 screenA268900Boundary09984 screenA268900Rows09728_09984 :=
  screenA268900Block09728_09856.append screenA268900Block09856_09984

end V8.RealModel.ScreenGrid
