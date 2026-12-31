import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows06912_06944 : List CellEndpoint := [
  ⟨3739460,4007311⟩,
  ⟨3739387,4007243⟩,
  ⟨3739314,4007175⟩,
  ⟨3739241,4007106⟩,
  ⟨3739168,4007038⟩,
  ⟨3739095,4006970⟩,
  ⟨3739022,4006901⟩,
  ⟨3738950,4006833⟩,
  ⟨3738877,4006765⟩,
  ⟨3738804,4006696⟩,
  ⟨3738731,4006628⟩,
  ⟨3738658,4006560⟩,
  ⟨3738585,4006492⟩,
  ⟨3738513,4006423⟩,
  ⟨3738440,4006355⟩,
  ⟨3738367,4006287⟩,
  ⟨3738294,4006219⟩,
  ⟨3738222,4006151⟩,
  ⟨3738149,4006082⟩,
  ⟨3738076,4006014⟩,
  ⟨3738003,4005946⟩,
  ⟨3737931,4005878⟩,
  ⟨3737858,4005810⟩,
  ⟨3737785,4005741⟩,
  ⟨3737713,4005673⟩,
  ⟨3737640,4005605⟩,
  ⟨3737567,4005537⟩,
  ⟨3737495,4005469⟩,
  ⟨3737422,4005401⟩,
  ⟨3737349,4005333⟩,
  ⟨3737277,4005264⟩,
  ⟨3737204,4005196⟩
]

theorem screenA268900Block06912_06944 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06912 screenA268900Boundary06944 screenA268900Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6912 screenA268900Rows06912_06944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06944_06976 : List CellEndpoint := [
  ⟨3737131,4005128⟩,
  ⟨3737059,4005060⟩,
  ⟨3736986,4004992⟩,
  ⟨3736914,4004924⟩,
  ⟨3736841,4004856⟩,
  ⟨3736769,4004788⟩,
  ⟨3736696,4004720⟩,
  ⟨3736623,4004652⟩,
  ⟨3736551,4004584⟩,
  ⟨3736478,4004516⟩,
  ⟨3736406,4004448⟩,
  ⟨3736333,4004380⟩,
  ⟨3736261,4004312⟩,
  ⟨3736188,4004244⟩,
  ⟨3736116,4004176⟩,
  ⟨3736043,4004108⟩,
  ⟨3735971,4004040⟩,
  ⟨3735898,4003972⟩,
  ⟨3735826,4003904⟩,
  ⟨3735754,4003836⟩,
  ⟨3735681,4003768⟩,
  ⟨3735609,4003701⟩,
  ⟨3735536,4003633⟩,
  ⟨3735464,4003565⟩,
  ⟨3735392,4003497⟩,
  ⟨3735319,4003429⟩,
  ⟨3735247,4003361⟩,
  ⟨3735174,4003293⟩,
  ⟨3735102,4003225⟩,
  ⟨3735030,4003158⟩,
  ⟨3734957,4003090⟩,
  ⟨3734885,4003022⟩
]

theorem screenA268900Block06944_06976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06944 screenA268900Boundary06976 screenA268900Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6944 screenA268900Rows06944_06976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06976_07008 : List CellEndpoint := [
  ⟨3734813,4002954⟩,
  ⟨3734740,4002886⟩,
  ⟨3734668,4002819⟩,
  ⟨3734596,4002751⟩,
  ⟨3734523,4002683⟩,
  ⟨3734451,4002615⟩,
  ⟨3734379,4002548⟩,
  ⟨3734307,4002480⟩,
  ⟨3734234,4002412⟩,
  ⟨3734162,4002344⟩,
  ⟨3734090,4002277⟩,
  ⟨3734018,4002209⟩,
  ⟨3733945,4002141⟩,
  ⟨3733873,4002073⟩,
  ⟨3733801,4002006⟩,
  ⟨3733729,4001938⟩,
  ⟨3733657,4001870⟩,
  ⟨3733584,4001803⟩,
  ⟨3733512,4001735⟩,
  ⟨3733440,4001667⟩,
  ⟨3733368,4001600⟩,
  ⟨3733296,4001532⟩,
  ⟨3733224,4001465⟩,
  ⟨3733152,4001397⟩,
  ⟨3733079,4001329⟩,
  ⟨3733007,4001262⟩,
  ⟨3732935,4001194⟩,
  ⟨3732863,4001127⟩,
  ⟨3732791,4001059⟩,
  ⟨3732719,4000992⟩,
  ⟨3732647,4000924⟩,
  ⟨3732575,4000856⟩
]

theorem screenA268900Block06976_07008 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06976 screenA268900Boundary07008 screenA268900Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 6976 screenA268900Rows06976_07008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07008_07040 : List CellEndpoint := [
  ⟨3732503,4000789⟩,
  ⟨3732431,4000721⟩,
  ⟨3732359,4000654⟩,
  ⟨3732287,4000586⟩,
  ⟨3732215,4000519⟩,
  ⟨3732143,4000451⟩,
  ⟨3732071,4000384⟩,
  ⟨3731999,4000316⟩,
  ⟨3731927,4000249⟩,
  ⟨3731855,4000182⟩,
  ⟨3731783,4000114⟩,
  ⟨3731711,4000047⟩,
  ⟨3731639,3999979⟩,
  ⟨3731567,3999912⟩,
  ⟨3731495,3999844⟩,
  ⟨3731423,3999777⟩,
  ⟨3731351,3999710⟩,
  ⟨3731279,3999642⟩,
  ⟨3731208,3999575⟩,
  ⟨3731136,3999507⟩,
  ⟨3731064,3999440⟩,
  ⟨3730992,3999373⟩,
  ⟨3730920,3999305⟩,
  ⟨3730848,3999238⟩,
  ⟨3730776,3999171⟩,
  ⟨3730705,3999103⟩,
  ⟨3730633,3999036⟩,
  ⟨3730561,3998969⟩,
  ⟨3730489,3998902⟩,
  ⟨3730417,3998834⟩,
  ⟨3730346,3998767⟩,
  ⟨3730274,3998700⟩
]

theorem screenA268900Block07008_07040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07008 screenA268900Boundary07040 screenA268900Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7008 screenA268900Rows07008_07040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07040_07072 : List CellEndpoint := [
  ⟨3730202,3998632⟩,
  ⟨3730130,3998565⟩,
  ⟨3730059,3998498⟩,
  ⟨3729987,3998431⟩,
  ⟨3729915,3998364⟩,
  ⟨3729843,3998296⟩,
  ⟨3729772,3998229⟩,
  ⟨3729700,3998162⟩,
  ⟨3729628,3998095⟩,
  ⟨3729557,3998028⟩,
  ⟨3729485,3997960⟩,
  ⟨3729413,3997893⟩,
  ⟨3729342,3997826⟩,
  ⟨3729270,3997759⟩,
  ⟨3729198,3997692⟩,
  ⟨3729127,3997625⟩,
  ⟨3729055,3997558⟩,
  ⟨3728984,3997490⟩,
  ⟨3728912,3997423⟩,
  ⟨3728840,3997356⟩,
  ⟨3728769,3997289⟩,
  ⟨3728697,3997222⟩,
  ⟨3728626,3997155⟩,
  ⟨3728554,3997088⟩,
  ⟨3728483,3997021⟩,
  ⟨3728411,3996954⟩,
  ⟨3728339,3996887⟩,
  ⟨3728268,3996820⟩,
  ⟨3728196,3996753⟩,
  ⟨3728125,3996686⟩,
  ⟨3728053,3996619⟩,
  ⟨3727982,3996552⟩
]

theorem screenA268900Block07040_07072 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07040 screenA268900Boundary07072 screenA268900Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7040 screenA268900Rows07040_07072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07072_07104 : List CellEndpoint := [
  ⟨3727911,3996485⟩,
  ⟨3727839,3996418⟩,
  ⟨3727768,3996351⟩,
  ⟨3727696,3996284⟩,
  ⟨3727625,3996217⟩,
  ⟨3727553,3996150⟩,
  ⟨3727482,3996083⟩,
  ⟨3727410,3996016⟩,
  ⟨3727339,3995949⟩,
  ⟨3727268,3995882⟩,
  ⟨3727196,3995815⟩,
  ⟨3727125,3995749⟩,
  ⟨3727053,3995682⟩,
  ⟨3726982,3995615⟩,
  ⟨3726911,3995548⟩,
  ⟨3726839,3995481⟩,
  ⟨3726768,3995414⟩,
  ⟨3726697,3995347⟩,
  ⟨3726625,3995281⟩,
  ⟨3726554,3995214⟩,
  ⟨3726483,3995147⟩,
  ⟨3726411,3995080⟩,
  ⟨3726340,3995013⟩,
  ⟨3726269,3994946⟩,
  ⟨3726198,3994880⟩,
  ⟨3726126,3994813⟩,
  ⟨3726055,3994746⟩,
  ⟨3725984,3994679⟩,
  ⟨3725913,3994613⟩,
  ⟨3725841,3994546⟩,
  ⟨3725770,3994479⟩,
  ⟨3725699,3994412⟩
]

theorem screenA268900Block07072_07104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07072 screenA268900Boundary07104 screenA268900Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7072 screenA268900Rows07072_07104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07104_07136 : List CellEndpoint := [
  ⟨3725628,3994346⟩,
  ⟨3725557,3994279⟩,
  ⟨3725485,3994212⟩,
  ⟨3725414,3994146⟩,
  ⟨3725343,3994079⟩,
  ⟨3725272,3994012⟩,
  ⟨3725201,3993946⟩,
  ⟨3725130,3993879⟩,
  ⟨3725058,3993812⟩,
  ⟨3724987,3993746⟩,
  ⟨3724916,3993679⟩,
  ⟨3724845,3993612⟩,
  ⟨3724774,3993546⟩,
  ⟨3724703,3993479⟩,
  ⟨3724632,3993413⟩,
  ⟨3724561,3993346⟩,
  ⟨3724490,3993279⟩,
  ⟨3724419,3993213⟩,
  ⟨3724347,3993146⟩,
  ⟨3724276,3993080⟩,
  ⟨3724205,3993013⟩,
  ⟨3724134,3992947⟩,
  ⟨3724063,3992880⟩,
  ⟨3723992,3992814⟩,
  ⟨3723921,3992747⟩,
  ⟨3723850,3992681⟩,
  ⟨3723779,3992614⟩,
  ⟨3723708,3992548⟩,
  ⟨3723637,3992481⟩,
  ⟨3723567,3992415⟩,
  ⟨3723496,3992348⟩,
  ⟨3723425,3992282⟩
]

theorem screenA268900Block07104_07136 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07104 screenA268900Boundary07136 screenA268900Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7104 screenA268900Rows07104_07136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows07136_07168 : List CellEndpoint := [
  ⟨3723354,3992215⟩,
  ⟨3723283,3992149⟩,
  ⟨3723212,3992082⟩,
  ⟨3723141,3992016⟩,
  ⟨3723070,3991950⟩,
  ⟨3722999,3991883⟩,
  ⟨3722928,3991817⟩,
  ⟨3722857,3991750⟩,
  ⟨3722787,3991684⟩,
  ⟨3722716,3991618⟩,
  ⟨3722645,3991551⟩,
  ⟨3722574,3991485⟩,
  ⟨3722503,3991419⟩,
  ⟨3722432,3991352⟩,
  ⟨3722362,3991286⟩,
  ⟨3722291,3991220⟩,
  ⟨3722220,3991153⟩,
  ⟨3722149,3991087⟩,
  ⟨3722079,3991021⟩,
  ⟨3722008,3990954⟩,
  ⟨3721937,3990888⟩,
  ⟨3721866,3990822⟩,
  ⟨3721796,3990756⟩,
  ⟨3721725,3990689⟩,
  ⟨3721654,3990623⟩,
  ⟨3721583,3990557⟩,
  ⟨3721513,3990491⟩,
  ⟨3721442,3990424⟩,
  ⟨3721371,3990358⟩,
  ⟨3721301,3990292⟩,
  ⟨3721230,3990226⟩,
  ⟨3721159,3990160⟩
]

theorem screenA268900Block07136_07168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07136 screenA268900Boundary07168 screenA268900Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 7136 screenA268900Rows07136_07168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows06912_06976 : List CellEndpoint := screenA268900Rows06912_06944++screenA268900Rows06944_06976
theorem screenA268900Block06912_06976 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06912 screenA268900Boundary06976 screenA268900Rows06912_06976 :=
  screenA268900Block06912_06944.append screenA268900Block06944_06976

def screenA268900Rows06976_07040 : List CellEndpoint := screenA268900Rows06976_07008++screenA268900Rows07008_07040
theorem screenA268900Block06976_07040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06976 screenA268900Boundary07040 screenA268900Rows06976_07040 :=
  screenA268900Block06976_07008.append screenA268900Block07008_07040

def screenA268900Rows06912_07040 : List CellEndpoint := screenA268900Rows06912_06976++screenA268900Rows06976_07040
theorem screenA268900Block06912_07040 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06912 screenA268900Boundary07040 screenA268900Rows06912_07040 :=
  screenA268900Block06912_06976.append screenA268900Block06976_07040

def screenA268900Rows07040_07104 : List CellEndpoint := screenA268900Rows07040_07072++screenA268900Rows07072_07104
theorem screenA268900Block07040_07104 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07040 screenA268900Boundary07104 screenA268900Rows07040_07104 :=
  screenA268900Block07040_07072.append screenA268900Block07072_07104

def screenA268900Rows07104_07168 : List CellEndpoint := screenA268900Rows07104_07136++screenA268900Rows07136_07168
theorem screenA268900Block07104_07168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07104 screenA268900Boundary07168 screenA268900Rows07104_07168 :=
  screenA268900Block07104_07136.append screenA268900Block07136_07168

def screenA268900Rows07040_07168 : List CellEndpoint := screenA268900Rows07040_07104++screenA268900Rows07104_07168
theorem screenA268900Block07040_07168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary07040 screenA268900Boundary07168 screenA268900Rows07040_07168 :=
  screenA268900Block07040_07104.append screenA268900Block07104_07168

def screenA268900Rows06912_07168 : List CellEndpoint := screenA268900Rows06912_07040++screenA268900Rows07040_07168
theorem screenA268900Block06912_07168 : GridCertificateBlock screenA268900Parameters screenA268900Boundary06912 screenA268900Boundary07168 screenA268900Rows06912_07168 :=
  screenA268900Block06912_07040.append screenA268900Block07040_07168

end V8.RealModel.ScreenGrid
