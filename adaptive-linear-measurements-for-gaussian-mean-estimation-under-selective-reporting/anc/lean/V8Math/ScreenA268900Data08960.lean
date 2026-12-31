import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows08960_08992 : List CellEndpoint := [
  ⟨3606169,3882945⟩,
  ⟨3606111,3882891⟩,
  ⟨3606052,3882837⟩,
  ⟨3605994,3882782⟩,
  ⟨3605935,3882728⟩,
  ⟨3605877,3882674⟩,
  ⟨3605818,3882620⟩,
  ⟨3605760,3882565⟩,
  ⟨3605701,3882511⟩,
  ⟨3605643,3882457⟩,
  ⟨3605585,3882403⟩,
  ⟨3605526,3882349⟩,
  ⟨3605468,3882294⟩,
  ⟨3605409,3882240⟩,
  ⟨3605351,3882186⟩,
  ⟨3605292,3882132⟩,
  ⟨3605234,3882078⟩,
  ⟨3605175,3882023⟩,
  ⟨3605117,3881969⟩,
  ⟨3605059,3881915⟩,
  ⟨3605000,3881861⟩,
  ⟨3604942,3881807⟩,
  ⟨3604883,3881753⟩,
  ⟨3604825,3881699⟩,
  ⟨3604767,3881644⟩,
  ⟨3604708,3881590⟩,
  ⟨3604650,3881536⟩,
  ⟨3604591,3881482⟩,
  ⟨3604533,3881428⟩,
  ⟨3604475,3881374⟩,
  ⟨3604416,3881320⟩,
  ⟨3604358,3881266⟩
]

theorem screenA268900Block08960_08992 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08960 screenA268900Boundary08992 screenA268900Rows08960_08992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8960 screenA268900Rows08960_08992 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08992_09024 : List CellEndpoint := [
  ⟨3604300,3881212⟩,
  ⟨3604241,3881158⟩,
  ⟨3604183,3881103⟩,
  ⟨3604124,3881049⟩,
  ⟨3604066,3880995⟩,
  ⟨3604008,3880941⟩,
  ⟨3603950,3880887⟩,
  ⟨3603891,3880833⟩,
  ⟨3603833,3880779⟩,
  ⟨3603775,3880725⟩,
  ⟨3603716,3880671⟩,
  ⟨3603658,3880617⟩,
  ⟨3603600,3880563⟩,
  ⟨3603541,3880509⟩,
  ⟨3603483,3880455⟩,
  ⟨3603425,3880401⟩,
  ⟨3603367,3880347⟩,
  ⟨3603308,3880293⟩,
  ⟨3603250,3880239⟩,
  ⟨3603192,3880185⟩,
  ⟨3603134,3880131⟩,
  ⟨3603075,3880077⟩,
  ⟨3603017,3880023⟩,
  ⟨3602959,3879969⟩,
  ⟨3602901,3879915⟩,
  ⟨3602842,3879861⟩,
  ⟨3602784,3879807⟩,
  ⟨3602726,3879753⟩,
  ⟨3602668,3879699⟩,
  ⟨3602610,3879645⟩,
  ⟨3602551,3879591⟩,
  ⟨3602493,3879538⟩
]

theorem screenA268900Block08992_09024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08992 screenA268900Boundary09024 screenA268900Rows08992_09024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 8992 screenA268900Rows08992_09024 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09024_09056 : List CellEndpoint := [
  ⟨3602435,3879484⟩,
  ⟨3602377,3879430⟩,
  ⟨3602319,3879376⟩,
  ⟨3602261,3879322⟩,
  ⟨3602202,3879268⟩,
  ⟨3602144,3879214⟩,
  ⟨3602086,3879160⟩,
  ⟨3602028,3879106⟩,
  ⟨3601970,3879053⟩,
  ⟨3601912,3878999⟩,
  ⟨3601854,3878945⟩,
  ⟨3601796,3878891⟩,
  ⟨3601737,3878837⟩,
  ⟨3601679,3878783⟩,
  ⟨3601621,3878729⟩,
  ⟨3601563,3878676⟩,
  ⟨3601505,3878622⟩,
  ⟨3601447,3878568⟩,
  ⟨3601389,3878514⟩,
  ⟨3601331,3878460⟩,
  ⟨3601273,3878406⟩,
  ⟨3601215,3878353⟩,
  ⟨3601157,3878299⟩,
  ⟨3601098,3878245⟩,
  ⟨3601040,3878191⟩,
  ⟨3600982,3878137⟩,
  ⟨3600924,3878084⟩,
  ⟨3600866,3878030⟩,
  ⟨3600808,3877976⟩,
  ⟨3600750,3877922⟩,
  ⟨3600692,3877869⟩,
  ⟨3600634,3877815⟩
]

theorem screenA268900Block09024_09056 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09024 screenA268900Boundary09056 screenA268900Rows09024_09056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9024 screenA268900Rows09024_09056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09056_09088 : List CellEndpoint := [
  ⟨3600576,3877761⟩,
  ⟨3600518,3877707⟩,
  ⟨3600460,3877654⟩,
  ⟨3600402,3877600⟩,
  ⟨3600344,3877546⟩,
  ⟨3600286,3877492⟩,
  ⟨3600228,3877439⟩,
  ⟨3600170,3877385⟩,
  ⟨3600112,3877331⟩,
  ⟨3600054,3877278⟩,
  ⟨3599996,3877224⟩,
  ⟨3599938,3877170⟩,
  ⟨3599880,3877117⟩,
  ⟨3599822,3877063⟩,
  ⟨3599764,3877009⟩,
  ⟨3599707,3876956⟩,
  ⟨3599649,3876902⟩,
  ⟨3599591,3876848⟩,
  ⟨3599533,3876795⟩,
  ⟨3599475,3876741⟩,
  ⟨3599417,3876687⟩,
  ⟨3599359,3876634⟩,
  ⟨3599301,3876580⟩,
  ⟨3599243,3876526⟩,
  ⟨3599185,3876473⟩,
  ⟨3599128,3876419⟩,
  ⟨3599070,3876366⟩,
  ⟨3599012,3876312⟩,
  ⟨3598954,3876258⟩,
  ⟨3598896,3876205⟩,
  ⟨3598838,3876151⟩,
  ⟨3598780,3876098⟩
]

theorem screenA268900Block09056_09088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09056 screenA268900Boundary09088 screenA268900Rows09056_09088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9056 screenA268900Rows09056_09088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09088_09120 : List CellEndpoint := [
  ⟨3598723,3876044⟩,
  ⟨3598665,3875990⟩,
  ⟨3598607,3875937⟩,
  ⟨3598549,3875883⟩,
  ⟨3598491,3875830⟩,
  ⟨3598433,3875776⟩,
  ⟨3598376,3875723⟩,
  ⟨3598318,3875669⟩,
  ⟨3598260,3875616⟩,
  ⟨3598202,3875562⟩,
  ⟨3598144,3875508⟩,
  ⟨3598087,3875455⟩,
  ⟨3598029,3875401⟩,
  ⟨3597971,3875348⟩,
  ⟨3597913,3875294⟩,
  ⟨3597855,3875241⟩,
  ⟨3597798,3875187⟩,
  ⟨3597740,3875134⟩,
  ⟨3597682,3875080⟩,
  ⟨3597624,3875027⟩,
  ⟨3597567,3874973⟩,
  ⟨3597509,3874920⟩,
  ⟨3597451,3874867⟩,
  ⟨3597393,3874813⟩,
  ⟨3597336,3874760⟩,
  ⟨3597278,3874706⟩,
  ⟨3597220,3874653⟩,
  ⟨3597163,3874599⟩,
  ⟨3597105,3874546⟩,
  ⟨3597047,3874492⟩,
  ⟨3596990,3874439⟩,
  ⟨3596932,3874386⟩
]

theorem screenA268900Block09088_09120 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09088 screenA268900Boundary09120 screenA268900Rows09088_09120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9088 screenA268900Rows09088_09120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09120_09152 : List CellEndpoint := [
  ⟨3596874,3874332⟩,
  ⟨3596817,3874279⟩,
  ⟨3596759,3874225⟩,
  ⟨3596701,3874172⟩,
  ⟨3596644,3874119⟩,
  ⟨3596586,3874065⟩,
  ⟨3596528,3874012⟩,
  ⟨3596471,3873958⟩,
  ⟨3596413,3873905⟩,
  ⟨3596355,3873852⟩,
  ⟨3596298,3873798⟩,
  ⟨3596240,3873745⟩,
  ⟨3596182,3873692⟩,
  ⟨3596125,3873638⟩,
  ⟨3596067,3873585⟩,
  ⟨3596010,3873532⟩,
  ⟨3595952,3873478⟩,
  ⟨3595895,3873425⟩,
  ⟨3595837,3873372⟩,
  ⟨3595779,3873318⟩,
  ⟨3595722,3873265⟩,
  ⟨3595664,3873212⟩,
  ⟨3595607,3873158⟩,
  ⟨3595549,3873105⟩,
  ⟨3595492,3873052⟩,
  ⟨3595434,3872999⟩,
  ⟨3595377,3872945⟩,
  ⟨3595319,3872892⟩,
  ⟨3595261,3872839⟩,
  ⟨3595204,3872785⟩,
  ⟨3595146,3872732⟩,
  ⟨3595089,3872679⟩
]

theorem screenA268900Block09120_09152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09120 screenA268900Boundary09152 screenA268900Rows09120_09152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9120 screenA268900Rows09120_09152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09152_09184 : List CellEndpoint := [
  ⟨3595031,3872626⟩,
  ⟨3594974,3872572⟩,
  ⟨3594916,3872519⟩,
  ⟨3594859,3872466⟩,
  ⟨3594801,3872413⟩,
  ⟨3594744,3872360⟩,
  ⟨3594686,3872306⟩,
  ⟨3594629,3872253⟩,
  ⟨3594571,3872200⟩,
  ⟨3594514,3872147⟩,
  ⟨3594457,3872094⟩,
  ⟨3594399,3872040⟩,
  ⟨3594342,3871987⟩,
  ⟨3594284,3871934⟩,
  ⟨3594227,3871881⟩,
  ⟨3594169,3871828⟩,
  ⟨3594112,3871774⟩,
  ⟨3594054,3871721⟩,
  ⟨3593997,3871668⟩,
  ⟨3593940,3871615⟩,
  ⟨3593882,3871562⟩,
  ⟨3593825,3871509⟩,
  ⟨3593767,3871456⟩,
  ⟨3593710,3871402⟩,
  ⟨3593653,3871349⟩,
  ⟨3593595,3871296⟩,
  ⟨3593538,3871243⟩,
  ⟨3593480,3871190⟩,
  ⟨3593423,3871137⟩,
  ⟨3593366,3871084⟩,
  ⟨3593308,3871031⟩,
  ⟨3593251,3870978⟩
]

theorem screenA268900Block09152_09184 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09152 screenA268900Boundary09184 screenA268900Rows09152_09184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9152 screenA268900Rows09152_09184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows09184_09216 : List CellEndpoint := [
  ⟨3593194,3870925⟩,
  ⟨3593136,3870871⟩,
  ⟨3593079,3870818⟩,
  ⟨3593022,3870765⟩,
  ⟨3592964,3870712⟩,
  ⟨3592907,3870659⟩,
  ⟨3592850,3870606⟩,
  ⟨3592792,3870553⟩,
  ⟨3592735,3870500⟩,
  ⟨3592678,3870447⟩,
  ⟨3592621,3870394⟩,
  ⟨3592563,3870341⟩,
  ⟨3592506,3870288⟩,
  ⟨3592449,3870235⟩,
  ⟨3592391,3870182⟩,
  ⟨3592334,3870129⟩,
  ⟨3592277,3870076⟩,
  ⟨3592220,3870023⟩,
  ⟨3592162,3869970⟩,
  ⟨3592105,3869917⟩,
  ⟨3592048,3869864⟩,
  ⟨3591991,3869811⟩,
  ⟨3591933,3869758⟩,
  ⟨3591876,3869705⟩,
  ⟨3591819,3869652⟩,
  ⟨3591762,3869599⟩,
  ⟨3591705,3869546⟩,
  ⟨3591647,3869493⟩,
  ⟨3591590,3869440⟩,
  ⟨3591533,3869387⟩,
  ⟨3591476,3869334⟩,
  ⟨3591419,3869282⟩
]

theorem screenA268900Block09184_09216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09184 screenA268900Boundary09216 screenA268900Rows09184_09216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 9184 screenA268900Rows09184_09216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows08960_09024 : List CellEndpoint := screenA268900Rows08960_08992++screenA268900Rows08992_09024
theorem screenA268900Block08960_09024 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08960 screenA268900Boundary09024 screenA268900Rows08960_09024 :=
  screenA268900Block08960_08992.append screenA268900Block08992_09024

def screenA268900Rows09024_09088 : List CellEndpoint := screenA268900Rows09024_09056++screenA268900Rows09056_09088
theorem screenA268900Block09024_09088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09024 screenA268900Boundary09088 screenA268900Rows09024_09088 :=
  screenA268900Block09024_09056.append screenA268900Block09056_09088

def screenA268900Rows08960_09088 : List CellEndpoint := screenA268900Rows08960_09024++screenA268900Rows09024_09088
theorem screenA268900Block08960_09088 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08960 screenA268900Boundary09088 screenA268900Rows08960_09088 :=
  screenA268900Block08960_09024.append screenA268900Block09024_09088

def screenA268900Rows09088_09152 : List CellEndpoint := screenA268900Rows09088_09120++screenA268900Rows09120_09152
theorem screenA268900Block09088_09152 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09088 screenA268900Boundary09152 screenA268900Rows09088_09152 :=
  screenA268900Block09088_09120.append screenA268900Block09120_09152

def screenA268900Rows09152_09216 : List CellEndpoint := screenA268900Rows09152_09184++screenA268900Rows09184_09216
theorem screenA268900Block09152_09216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09152 screenA268900Boundary09216 screenA268900Rows09152_09216 :=
  screenA268900Block09152_09184.append screenA268900Block09184_09216

def screenA268900Rows09088_09216 : List CellEndpoint := screenA268900Rows09088_09152++screenA268900Rows09152_09216
theorem screenA268900Block09088_09216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary09088 screenA268900Boundary09216 screenA268900Rows09088_09216 :=
  screenA268900Block09088_09152.append screenA268900Block09152_09216

def screenA268900Rows08960_09216 : List CellEndpoint := screenA268900Rows08960_09088++screenA268900Rows09088_09216
theorem screenA268900Block08960_09216 : GridCertificateBlock screenA268900Parameters screenA268900Boundary08960 screenA268900Boundary09216 screenA268900Rows08960_09216 :=
  screenA268900Block08960_09088.append screenA268900Block09088_09216

end V8.RealModel.ScreenGrid
