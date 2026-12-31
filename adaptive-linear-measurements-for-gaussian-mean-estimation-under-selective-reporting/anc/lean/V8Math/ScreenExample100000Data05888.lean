import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows05888_05920 : List CellEndpoint := [
  ⟨3553655,3833236⟩,
  ⟨3553566,3833153⟩,
  ⟨3553476,3833069⟩,
  ⟨3553386,3832986⟩,
  ⟨3553297,3832902⟩,
  ⟨3553207,3832819⟩,
  ⟨3553118,3832735⟩,
  ⟨3553028,3832652⟩,
  ⟨3552939,3832568⟩,
  ⟨3552849,3832485⟩,
  ⟨3552760,3832401⟩,
  ⟨3552670,3832318⟩,
  ⟨3552581,3832235⟩,
  ⟨3552491,3832151⟩,
  ⟨3552402,3832068⟩,
  ⟨3552313,3831985⟩,
  ⟨3552223,3831901⟩,
  ⟨3552134,3831818⟩,
  ⟨3552045,3831735⟩,
  ⟨3551955,3831651⟩,
  ⟨3551866,3831568⟩,
  ⟨3551776,3831485⟩,
  ⟨3551687,3831402⟩,
  ⟨3551598,3831318⟩,
  ⟨3551509,3831235⟩,
  ⟨3551419,3831152⟩,
  ⟨3551330,3831069⟩,
  ⟨3551241,3830986⟩,
  ⟨3551152,3830902⟩,
  ⟨3551062,3830819⟩,
  ⟨3550973,3830736⟩,
  ⟨3550884,3830653⟩
]

theorem screenExample100000Block05888_05920 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05888 screenExample100000Boundary05920 screenExample100000Rows05888_05920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5888 screenExample100000Rows05888_05920 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05920_05952 : List CellEndpoint := [
  ⟨3550795,3830570⟩,
  ⟨3550706,3830487⟩,
  ⟨3550616,3830404⟩,
  ⟨3550527,3830320⟩,
  ⟨3550438,3830237⟩,
  ⟨3550349,3830154⟩,
  ⟨3550260,3830071⟩,
  ⟨3550171,3829988⟩,
  ⟨3550082,3829905⟩,
  ⟨3549993,3829822⟩,
  ⟨3549903,3829739⟩,
  ⟨3549814,3829656⟩,
  ⟨3549725,3829573⟩,
  ⟨3549636,3829490⟩,
  ⟨3549547,3829407⟩,
  ⟨3549458,3829324⟩,
  ⟨3549369,3829241⟩,
  ⟨3549280,3829159⟩,
  ⟨3549191,3829076⟩,
  ⟨3549102,3828993⟩,
  ⟨3549013,3828910⟩,
  ⟨3548925,3828827⟩,
  ⟨3548836,3828744⟩,
  ⟨3548747,3828661⟩,
  ⟨3548658,3828578⟩,
  ⟨3548569,3828496⟩,
  ⟨3548480,3828413⟩,
  ⟨3548391,3828330⟩,
  ⟨3548302,3828247⟩,
  ⟨3548214,3828164⟩,
  ⟨3548125,3828082⟩,
  ⟨3548036,3827999⟩
]

theorem screenExample100000Block05920_05952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05920 screenExample100000Boundary05952 screenExample100000Rows05920_05952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5920 screenExample100000Rows05920_05952 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05952_05984 : List CellEndpoint := [
  ⟨3547947,3827916⟩,
  ⟨3547858,3827833⟩,
  ⟨3547770,3827751⟩,
  ⟨3547681,3827668⟩,
  ⟨3547592,3827585⟩,
  ⟨3547503,3827503⟩,
  ⟨3547415,3827420⟩,
  ⟨3547326,3827337⟩,
  ⟨3547237,3827255⟩,
  ⟨3547149,3827172⟩,
  ⟨3547060,3827090⟩,
  ⟨3546971,3827007⟩,
  ⟨3546883,3826924⟩,
  ⟨3546794,3826842⟩,
  ⟨3546706,3826759⟩,
  ⟨3546617,3826677⟩,
  ⟨3546528,3826594⟩,
  ⟨3546440,3826512⟩,
  ⟨3546351,3826429⟩,
  ⟨3546263,3826347⟩,
  ⟨3546174,3826264⟩,
  ⟨3546086,3826182⟩,
  ⟨3545997,3826099⟩,
  ⟨3545909,3826017⟩,
  ⟨3545820,3825934⟩,
  ⟨3545732,3825852⟩,
  ⟨3545643,3825769⟩,
  ⟨3545555,3825687⟩,
  ⟨3545466,3825605⟩,
  ⟨3545378,3825522⟩,
  ⟨3545290,3825440⟩,
  ⟨3545201,3825358⟩
]

theorem screenExample100000Block05952_05984 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05952 screenExample100000Boundary05984 screenExample100000Rows05952_05984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5952 screenExample100000Rows05952_05984 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05984_06016 : List CellEndpoint := [
  ⟨3545113,3825275⟩,
  ⟨3545025,3825193⟩,
  ⟨3544936,3825111⟩,
  ⟨3544848,3825028⟩,
  ⟨3544760,3824946⟩,
  ⟨3544671,3824864⟩,
  ⟨3544583,3824781⟩,
  ⟨3544495,3824699⟩,
  ⟨3544406,3824617⟩,
  ⟨3544318,3824535⟩,
  ⟨3544230,3824452⟩,
  ⟨3544142,3824370⟩,
  ⟨3544053,3824288⟩,
  ⟨3543965,3824206⟩,
  ⟨3543877,3824124⟩,
  ⟨3543789,3824042⟩,
  ⟨3543701,3823959⟩,
  ⟨3543612,3823877⟩,
  ⟨3543524,3823795⟩,
  ⟨3543436,3823713⟩,
  ⟨3543348,3823631⟩,
  ⟨3543260,3823549⟩,
  ⟨3543172,3823467⟩,
  ⟨3543084,3823385⟩,
  ⟨3542996,3823303⟩,
  ⟨3542908,3823221⟩,
  ⟨3542820,3823139⟩,
  ⟨3542732,3823057⟩,
  ⟨3542643,3822975⟩,
  ⟨3542555,3822893⟩,
  ⟨3542467,3822811⟩,
  ⟨3542379,3822729⟩
]

theorem screenExample100000Block05984_06016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05984 screenExample100000Boundary06016 screenExample100000Rows05984_06016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 5984 screenExample100000Rows05984_06016 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06016_06048 : List CellEndpoint := [
  ⟨3542291,3822647⟩,
  ⟨3542204,3822565⟩,
  ⟨3542116,3822483⟩,
  ⟨3542028,3822401⟩,
  ⟨3541940,3822319⟩,
  ⟨3541852,3822237⟩,
  ⟨3541764,3822155⟩,
  ⟨3541676,3822073⟩,
  ⟨3541588,3821992⟩,
  ⟨3541500,3821910⟩,
  ⟨3541412,3821828⟩,
  ⟨3541324,3821746⟩,
  ⟨3541237,3821664⟩,
  ⟨3541149,3821582⟩,
  ⟨3541061,3821501⟩,
  ⟨3540973,3821419⟩,
  ⟨3540885,3821337⟩,
  ⟨3540798,3821255⟩,
  ⟨3540710,3821174⟩,
  ⟨3540622,3821092⟩,
  ⟨3540534,3821010⟩,
  ⟨3540447,3820928⟩,
  ⟨3540359,3820847⟩,
  ⟨3540271,3820765⟩,
  ⟨3540184,3820683⟩,
  ⟨3540096,3820602⟩,
  ⟨3540008,3820520⟩,
  ⟨3539921,3820439⟩,
  ⟨3539833,3820357⟩,
  ⟨3539745,3820275⟩,
  ⟨3539658,3820194⟩,
  ⟨3539570,3820112⟩
]

theorem screenExample100000Block06016_06048 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06016 screenExample100000Boundary06048 screenExample100000Rows06016_06048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6016 screenExample100000Rows06016_06048 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06048_06080 : List CellEndpoint := [
  ⟨3539483,3820031⟩,
  ⟨3539395,3819949⟩,
  ⟨3539307,3819867⟩,
  ⟨3539220,3819786⟩,
  ⟨3539132,3819704⟩,
  ⟨3539045,3819623⟩,
  ⟨3538957,3819541⟩,
  ⟨3538870,3819460⟩,
  ⟨3538782,3819378⟩,
  ⟨3538695,3819297⟩,
  ⟨3538607,3819216⟩,
  ⟨3538520,3819134⟩,
  ⟨3538433,3819053⟩,
  ⟨3538345,3818971⟩,
  ⟨3538258,3818890⟩,
  ⟨3538170,3818808⟩,
  ⟨3538083,3818727⟩,
  ⟨3537996,3818646⟩,
  ⟨3537908,3818564⟩,
  ⟨3537821,3818483⟩,
  ⟨3537733,3818402⟩,
  ⟨3537646,3818320⟩,
  ⟨3537559,3818239⟩,
  ⟨3537472,3818158⟩,
  ⟨3537384,3818076⟩,
  ⟨3537297,3817995⟩,
  ⟨3537210,3817914⟩,
  ⟨3537122,3817833⟩,
  ⟨3537035,3817751⟩,
  ⟨3536948,3817670⟩,
  ⟨3536861,3817589⟩,
  ⟨3536774,3817508⟩
]

theorem screenExample100000Block06048_06080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06048 screenExample100000Boundary06080 screenExample100000Rows06048_06080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6048 screenExample100000Rows06048_06080 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06080_06112 : List CellEndpoint := [
  ⟨3536686,3817427⟩,
  ⟨3536599,3817345⟩,
  ⟨3536512,3817264⟩,
  ⟨3536425,3817183⟩,
  ⟨3536338,3817102⟩,
  ⟨3536251,3817021⟩,
  ⟨3536164,3816940⟩,
  ⟨3536076,3816859⟩,
  ⟨3535989,3816777⟩,
  ⟨3535902,3816696⟩,
  ⟨3535815,3816615⟩,
  ⟨3535728,3816534⟩,
  ⟨3535641,3816453⟩,
  ⟨3535554,3816372⟩,
  ⟨3535467,3816291⟩,
  ⟨3535380,3816210⟩,
  ⟨3535293,3816129⟩,
  ⟨3535206,3816048⟩,
  ⟨3535119,3815967⟩,
  ⟨3535032,3815886⟩,
  ⟨3534945,3815805⟩,
  ⟨3534858,3815724⟩,
  ⟨3534771,3815643⟩,
  ⟨3534684,3815562⟩,
  ⟨3534598,3815482⟩,
  ⟨3534511,3815401⟩,
  ⟨3534424,3815320⟩,
  ⟨3534337,3815239⟩,
  ⟨3534250,3815158⟩,
  ⟨3534163,3815077⟩,
  ⟨3534076,3814996⟩,
  ⟨3533990,3814916⟩
]

theorem screenExample100000Block06080_06112 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06080 screenExample100000Boundary06112 screenExample100000Rows06080_06112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6080 screenExample100000Rows06080_06112 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06112_06144 : List CellEndpoint := [
  ⟨3533903,3814835⟩,
  ⟨3533816,3814754⟩,
  ⟨3533729,3814673⟩,
  ⟨3533642,3814592⟩,
  ⟨3533556,3814512⟩,
  ⟨3533469,3814431⟩,
  ⟨3533382,3814350⟩,
  ⟨3533295,3814269⟩,
  ⟨3533209,3814189⟩,
  ⟨3533122,3814108⟩,
  ⟨3533035,3814027⟩,
  ⟨3532949,3813947⟩,
  ⟨3532862,3813866⟩,
  ⟨3532775,3813785⟩,
  ⟨3532689,3813705⟩,
  ⟨3532602,3813624⟩,
  ⟨3532515,3813543⟩,
  ⟨3532429,3813463⟩,
  ⟨3532342,3813382⟩,
  ⟨3532256,3813301⟩,
  ⟨3532169,3813221⟩,
  ⟨3532083,3813140⟩,
  ⟨3531996,3813060⟩,
  ⟨3531910,3812979⟩,
  ⟨3531823,3812899⟩,
  ⟨3531736,3812818⟩,
  ⟨3531650,3812738⟩,
  ⟨3531564,3812657⟩,
  ⟨3531477,3812577⟩,
  ⟨3531391,3812496⟩,
  ⟨3531304,3812416⟩,
  ⟨3531218,3812335⟩
]

theorem screenExample100000Block06112_06144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06112 screenExample100000Boundary06144 screenExample100000Rows06112_06144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6112 screenExample100000Rows06112_06144 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows05888_05952 : List CellEndpoint := screenExample100000Rows05888_05920++screenExample100000Rows05920_05952
theorem screenExample100000Block05888_05952 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05888 screenExample100000Boundary05952 screenExample100000Rows05888_05952 :=
  screenExample100000Block05888_05920.append screenExample100000Block05920_05952

def screenExample100000Rows05952_06016 : List CellEndpoint := screenExample100000Rows05952_05984++screenExample100000Rows05984_06016
theorem screenExample100000Block05952_06016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05952 screenExample100000Boundary06016 screenExample100000Rows05952_06016 :=
  screenExample100000Block05952_05984.append screenExample100000Block05984_06016

def screenExample100000Rows05888_06016 : List CellEndpoint := screenExample100000Rows05888_05952++screenExample100000Rows05952_06016
theorem screenExample100000Block05888_06016 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05888 screenExample100000Boundary06016 screenExample100000Rows05888_06016 :=
  screenExample100000Block05888_05952.append screenExample100000Block05952_06016

def screenExample100000Rows06016_06080 : List CellEndpoint := screenExample100000Rows06016_06048++screenExample100000Rows06048_06080
theorem screenExample100000Block06016_06080 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06016 screenExample100000Boundary06080 screenExample100000Rows06016_06080 :=
  screenExample100000Block06016_06048.append screenExample100000Block06048_06080

def screenExample100000Rows06080_06144 : List CellEndpoint := screenExample100000Rows06080_06112++screenExample100000Rows06112_06144
theorem screenExample100000Block06080_06144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06080 screenExample100000Boundary06144 screenExample100000Rows06080_06144 :=
  screenExample100000Block06080_06112.append screenExample100000Block06112_06144

def screenExample100000Rows06016_06144 : List CellEndpoint := screenExample100000Rows06016_06080++screenExample100000Rows06080_06144
theorem screenExample100000Block06016_06144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06016 screenExample100000Boundary06144 screenExample100000Rows06016_06144 :=
  screenExample100000Block06016_06080.append screenExample100000Block06080_06144

def screenExample100000Rows05888_06144 : List CellEndpoint := screenExample100000Rows05888_06016++screenExample100000Rows06016_06144
theorem screenExample100000Block05888_06144 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary05888 screenExample100000Boundary06144 screenExample100000Rows05888_06144 :=
  screenExample100000Block05888_06016.append screenExample100000Block06016_06144

end V8.RealModel.ScreenGrid
