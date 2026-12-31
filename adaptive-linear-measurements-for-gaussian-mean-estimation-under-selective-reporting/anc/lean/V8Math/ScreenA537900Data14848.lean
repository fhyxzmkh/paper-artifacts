import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows14848_14880 : List CellEndpoint := [
  ⟨3528053,3816683⟩,
  ⟨3528015,3816650⟩,
  ⟨3527978,3816617⟩,
  ⟨3527941,3816584⟩,
  ⟨3527903,3816550⟩,
  ⟨3527866,3816517⟩,
  ⟨3527829,3816484⟩,
  ⟨3527791,3816451⟩,
  ⟨3527754,3816417⟩,
  ⟨3527717,3816384⟩,
  ⟨3527679,3816351⟩,
  ⟨3527642,3816318⟩,
  ⟨3527604,3816284⟩,
  ⟨3527567,3816251⟩,
  ⟨3527530,3816218⟩,
  ⟨3527492,3816185⟩,
  ⟨3527455,3816152⟩,
  ⟨3527418,3816118⟩,
  ⟨3527380,3816085⟩,
  ⟨3527343,3816052⟩,
  ⟨3527306,3816019⟩,
  ⟨3527269,3815986⟩,
  ⟨3527231,3815952⟩,
  ⟨3527194,3815919⟩,
  ⟨3527157,3815886⟩,
  ⟨3527119,3815853⟩,
  ⟨3527082,3815820⟩,
  ⟨3527045,3815786⟩,
  ⟨3527007,3815753⟩,
  ⟨3526970,3815720⟩,
  ⟨3526933,3815687⟩,
  ⟨3526895,3815654⟩
]

theorem screenA537900Block14848_14880 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14848 screenA537900Boundary14880 screenA537900Rows14848_14880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14848 screenA537900Rows14848_14880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14880_14912 : List CellEndpoint := [
  ⟨3526858,3815620⟩,
  ⟨3526821,3815587⟩,
  ⟨3526784,3815554⟩,
  ⟨3526746,3815521⟩,
  ⟨3526709,3815488⟩,
  ⟨3526672,3815454⟩,
  ⟨3526634,3815421⟩,
  ⟨3526597,3815388⟩,
  ⟨3526560,3815355⟩,
  ⟨3526523,3815322⟩,
  ⟨3526485,3815289⟩,
  ⟨3526448,3815255⟩,
  ⟨3526411,3815222⟩,
  ⟨3526373,3815189⟩,
  ⟨3526336,3815156⟩,
  ⟨3526299,3815123⟩,
  ⟨3526262,3815090⟩,
  ⟨3526224,3815056⟩,
  ⟨3526187,3815023⟩,
  ⟨3526150,3814990⟩,
  ⟨3526113,3814957⟩,
  ⟨3526075,3814924⟩,
  ⟨3526038,3814891⟩,
  ⟨3526001,3814858⟩,
  ⟨3525964,3814824⟩,
  ⟨3525926,3814791⟩,
  ⟨3525889,3814758⟩,
  ⟨3525852,3814725⟩,
  ⟨3525815,3814692⟩,
  ⟨3525777,3814659⟩,
  ⟨3525740,3814626⟩,
  ⟨3525703,3814593⟩
]

theorem screenA537900Block14880_14912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14880 screenA537900Boundary14912 screenA537900Rows14880_14912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14880 screenA537900Rows14880_14912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14912_14944 : List CellEndpoint := [
  ⟨3525666,3814559⟩,
  ⟨3525628,3814526⟩,
  ⟨3525591,3814493⟩,
  ⟨3525554,3814460⟩,
  ⟨3525517,3814427⟩,
  ⟨3525479,3814394⟩,
  ⟨3525442,3814361⟩,
  ⟨3525405,3814328⟩,
  ⟨3525368,3814294⟩,
  ⟨3525330,3814261⟩,
  ⟨3525293,3814228⟩,
  ⟨3525256,3814195⟩,
  ⟨3525219,3814162⟩,
  ⟨3525182,3814129⟩,
  ⟨3525144,3814096⟩,
  ⟨3525107,3814063⟩,
  ⟨3525070,3814030⟩,
  ⟨3525033,3813997⟩,
  ⟨3524996,3813964⟩,
  ⟨3524958,3813930⟩,
  ⟨3524921,3813897⟩,
  ⟨3524884,3813864⟩,
  ⟨3524847,3813831⟩,
  ⟨3524810,3813798⟩,
  ⟨3524772,3813765⟩,
  ⟨3524735,3813732⟩,
  ⟨3524698,3813699⟩,
  ⟨3524661,3813666⟩,
  ⟨3524624,3813633⟩,
  ⟨3524586,3813600⟩,
  ⟨3524549,3813567⟩,
  ⟨3524512,3813534⟩
]

theorem screenA537900Block14912_14944 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14912 screenA537900Boundary14944 screenA537900Rows14912_14944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14912 screenA537900Rows14912_14944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14944_14976 : List CellEndpoint := [
  ⟨3524475,3813500⟩,
  ⟨3524438,3813467⟩,
  ⟨3524401,3813434⟩,
  ⟨3524363,3813401⟩,
  ⟨3524326,3813368⟩,
  ⟨3524289,3813335⟩,
  ⟨3524252,3813302⟩,
  ⟨3524215,3813269⟩,
  ⟨3524178,3813236⟩,
  ⟨3524140,3813203⟩,
  ⟨3524103,3813170⟩,
  ⟨3524066,3813137⟩,
  ⟨3524029,3813104⟩,
  ⟨3523992,3813071⟩,
  ⟨3523955,3813038⟩,
  ⟨3523918,3813005⟩,
  ⟨3523880,3812972⟩,
  ⟨3523843,3812939⟩,
  ⟨3523806,3812906⟩,
  ⟨3523769,3812873⟩,
  ⟨3523732,3812840⟩,
  ⟨3523695,3812807⟩,
  ⟨3523658,3812774⟩,
  ⟨3523620,3812741⟩,
  ⟨3523583,3812708⟩,
  ⟨3523546,3812675⟩,
  ⟨3523509,3812642⟩,
  ⟨3523472,3812609⟩,
  ⟨3523435,3812576⟩,
  ⟨3523398,3812543⟩,
  ⟨3523361,3812510⟩,
  ⟨3523323,3812477⟩
]

theorem screenA537900Block14944_14976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14944 screenA537900Boundary14976 screenA537900Rows14944_14976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14944 screenA537900Rows14944_14976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14976_15008 : List CellEndpoint := [
  ⟨3523286,3812444⟩,
  ⟨3523249,3812411⟩,
  ⟨3523212,3812378⟩,
  ⟨3523175,3812345⟩,
  ⟨3523138,3812312⟩,
  ⟨3523101,3812279⟩,
  ⟨3523064,3812246⟩,
  ⟨3523027,3812213⟩,
  ⟨3522989,3812180⟩,
  ⟨3522952,3812147⟩,
  ⟨3522915,3812114⟩,
  ⟨3522878,3812081⟩,
  ⟨3522841,3812048⟩,
  ⟨3522804,3812015⟩,
  ⟨3522767,3811982⟩,
  ⟨3522730,3811949⟩,
  ⟨3522693,3811916⟩,
  ⟨3522656,3811883⟩,
  ⟨3522619,3811850⟩,
  ⟨3522581,3811817⟩,
  ⟨3522544,3811784⟩,
  ⟨3522507,3811751⟩,
  ⟨3522470,3811718⟩,
  ⟨3522433,3811685⟩,
  ⟨3522396,3811652⟩,
  ⟨3522359,3811619⟩,
  ⟨3522322,3811586⟩,
  ⟨3522285,3811553⟩,
  ⟨3522248,3811520⟩,
  ⟨3522211,3811487⟩,
  ⟨3522174,3811454⟩,
  ⟨3522137,3811422⟩
]

theorem screenA537900Block14976_15008 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14976 screenA537900Boundary15008 screenA537900Rows14976_15008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 14976 screenA537900Rows14976_15008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15008_15040 : List CellEndpoint := [
  ⟨3522100,3811389⟩,
  ⟨3522063,3811356⟩,
  ⟨3522025,3811323⟩,
  ⟨3521988,3811290⟩,
  ⟨3521951,3811257⟩,
  ⟨3521914,3811224⟩,
  ⟨3521877,3811191⟩,
  ⟨3521840,3811158⟩,
  ⟨3521803,3811125⟩,
  ⟨3521766,3811092⟩,
  ⟨3521729,3811059⟩,
  ⟨3521692,3811026⟩,
  ⟨3521655,3810994⟩,
  ⟨3521618,3810961⟩,
  ⟨3521581,3810928⟩,
  ⟨3521544,3810895⟩,
  ⟨3521507,3810862⟩,
  ⟨3521470,3810829⟩,
  ⟨3521433,3810796⟩,
  ⟨3521396,3810763⟩,
  ⟨3521359,3810730⟩,
  ⟨3521322,3810697⟩,
  ⟨3521285,3810664⟩,
  ⟨3521248,3810632⟩,
  ⟨3521211,3810599⟩,
  ⟨3521174,3810566⟩,
  ⟨3521137,3810533⟩,
  ⟨3521100,3810500⟩,
  ⟨3521063,3810467⟩,
  ⟨3521026,3810434⟩,
  ⟨3520989,3810401⟩,
  ⟨3520952,3810369⟩
]

theorem screenA537900Block15008_15040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15008 screenA537900Boundary15040 screenA537900Rows15008_15040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15008 screenA537900Rows15008_15040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15040_15072 : List CellEndpoint := [
  ⟨3520915,3810336⟩,
  ⟨3520878,3810303⟩,
  ⟨3520841,3810270⟩,
  ⟨3520804,3810237⟩,
  ⟨3520767,3810204⟩,
  ⟨3520730,3810171⟩,
  ⟨3520693,3810138⟩,
  ⟨3520656,3810106⟩,
  ⟨3520619,3810073⟩,
  ⟨3520582,3810040⟩,
  ⟨3520545,3810007⟩,
  ⟨3520508,3809974⟩,
  ⟨3520471,3809941⟩,
  ⟨3520434,3809908⟩,
  ⟨3520397,3809876⟩,
  ⟨3520360,3809843⟩,
  ⟨3520323,3809810⟩,
  ⟨3520286,3809777⟩,
  ⟨3520249,3809744⟩,
  ⟨3520212,3809711⟩,
  ⟨3520175,3809679⟩,
  ⟨3520138,3809646⟩,
  ⟨3520102,3809613⟩,
  ⟨3520065,3809580⟩,
  ⟨3520028,3809547⟩,
  ⟨3519991,3809514⟩,
  ⟨3519954,3809482⟩,
  ⟨3519917,3809449⟩,
  ⟨3519880,3809416⟩,
  ⟨3519843,3809383⟩,
  ⟨3519806,3809350⟩,
  ⟨3519769,3809317⟩
]

theorem screenA537900Block15040_15072 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15040 screenA537900Boundary15072 screenA537900Rows15040_15072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15040 screenA537900Rows15040_15072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15072_15104 : List CellEndpoint := [
  ⟨3519732,3809285⟩,
  ⟨3519695,3809252⟩,
  ⟨3519658,3809219⟩,
  ⟨3519621,3809186⟩,
  ⟨3519584,3809153⟩,
  ⟨3519547,3809121⟩,
  ⟨3519511,3809088⟩,
  ⟨3519474,3809055⟩,
  ⟨3519437,3809022⟩,
  ⟨3519400,3808989⟩,
  ⟨3519363,3808957⟩,
  ⟨3519326,3808924⟩,
  ⟨3519289,3808891⟩,
  ⟨3519252,3808858⟩,
  ⟨3519215,3808825⟩,
  ⟨3519178,3808793⟩,
  ⟨3519141,3808760⟩,
  ⟨3519105,3808727⟩,
  ⟨3519068,3808694⟩,
  ⟨3519031,3808662⟩,
  ⟨3518994,3808629⟩,
  ⟨3518957,3808596⟩,
  ⟨3518920,3808563⟩,
  ⟨3518883,3808531⟩,
  ⟨3518846,3808498⟩,
  ⟨3518809,3808465⟩,
  ⟨3518773,3808432⟩,
  ⟨3518736,3808399⟩,
  ⟨3518699,3808367⟩,
  ⟨3518662,3808334⟩,
  ⟨3518625,3808301⟩,
  ⟨3518588,3808268⟩
]

theorem screenA537900Block15072_15104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15072 screenA537900Boundary15104 screenA537900Rows15072_15104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15072 screenA537900Rows15072_15104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15104_15136 : List CellEndpoint := [
  ⟨3518551,3808236⟩,
  ⟨3518514,3808203⟩,
  ⟨3518478,3808170⟩,
  ⟨3518441,3808137⟩,
  ⟨3518404,3808105⟩,
  ⟨3518367,3808072⟩,
  ⟨3518330,3808039⟩,
  ⟨3518293,3808006⟩,
  ⟨3518256,3807974⟩,
  ⟨3518220,3807941⟩,
  ⟨3518183,3807908⟩,
  ⟨3518146,3807876⟩,
  ⟨3518109,3807843⟩,
  ⟨3518072,3807810⟩,
  ⟨3518035,3807777⟩,
  ⟨3517999,3807745⟩,
  ⟨3517962,3807712⟩,
  ⟨3517925,3807679⟩,
  ⟨3517888,3807646⟩,
  ⟨3517851,3807614⟩,
  ⟨3517814,3807581⟩,
  ⟨3517778,3807548⟩,
  ⟨3517741,3807516⟩,
  ⟨3517704,3807483⟩,
  ⟨3517667,3807450⟩,
  ⟨3517630,3807418⟩,
  ⟨3517593,3807385⟩,
  ⟨3517557,3807352⟩,
  ⟨3517520,3807319⟩,
  ⟨3517483,3807287⟩,
  ⟨3517446,3807254⟩,
  ⟨3517409,3807221⟩
]

theorem screenA537900Block15104_15136 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15104 screenA537900Boundary15136 screenA537900Rows15104_15136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15104 screenA537900Rows15104_15136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15136_15168 : List CellEndpoint := [
  ⟨3517372,3807189⟩,
  ⟨3517336,3807156⟩,
  ⟨3517299,3807123⟩,
  ⟨3517262,3807091⟩,
  ⟨3517225,3807058⟩,
  ⟨3517188,3807025⟩,
  ⟨3517152,3806993⟩,
  ⟨3517115,3806960⟩,
  ⟨3517078,3806927⟩,
  ⟨3517041,3806895⟩,
  ⟨3517004,3806862⟩,
  ⟨3516968,3806829⟩,
  ⟨3516931,3806796⟩,
  ⟨3516894,3806764⟩,
  ⟨3516857,3806731⟩,
  ⟨3516820,3806699⟩,
  ⟨3516784,3806666⟩,
  ⟨3516747,3806633⟩,
  ⟨3516710,3806601⟩,
  ⟨3516673,3806568⟩,
  ⟨3516637,3806535⟩,
  ⟨3516600,3806503⟩,
  ⟨3516563,3806470⟩,
  ⟨3516526,3806437⟩,
  ⟨3516490,3806405⟩,
  ⟨3516453,3806372⟩,
  ⟨3516416,3806339⟩,
  ⟨3516379,3806307⟩,
  ⟨3516342,3806274⟩,
  ⟨3516306,3806241⟩,
  ⟨3516269,3806209⟩,
  ⟨3516232,3806176⟩
]

theorem screenA537900Block15136_15168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15136 screenA537900Boundary15168 screenA537900Rows15136_15168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15136 screenA537900Rows15136_15168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15168_15200 : List CellEndpoint := [
  ⟨3516195,3806144⟩,
  ⟨3516159,3806111⟩,
  ⟨3516122,3806078⟩,
  ⟨3516085,3806046⟩,
  ⟨3516048,3806013⟩,
  ⟨3516012,3805980⟩,
  ⟨3515975,3805948⟩,
  ⟨3515938,3805915⟩,
  ⟨3515901,3805883⟩,
  ⟨3515865,3805850⟩,
  ⟨3515828,3805817⟩,
  ⟨3515791,3805785⟩,
  ⟨3515755,3805752⟩,
  ⟨3515718,3805720⟩,
  ⟨3515681,3805687⟩,
  ⟨3515644,3805654⟩,
  ⟨3515608,3805622⟩,
  ⟨3515571,3805589⟩,
  ⟨3515534,3805557⟩,
  ⟨3515497,3805524⟩,
  ⟨3515461,3805491⟩,
  ⟨3515424,3805459⟩,
  ⟨3515387,3805426⟩,
  ⟨3515351,3805394⟩,
  ⟨3515314,3805361⟩,
  ⟨3515277,3805328⟩,
  ⟨3515241,3805296⟩,
  ⟨3515204,3805263⟩,
  ⟨3515167,3805231⟩,
  ⟨3515130,3805198⟩,
  ⟨3515094,3805166⟩,
  ⟨3515057,3805133⟩
]

theorem screenA537900Block15168_15200 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15168 screenA537900Boundary15200 screenA537900Rows15168_15200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15168 screenA537900Rows15168_15200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15200_15232 : List CellEndpoint := [
  ⟨3515020,3805100⟩,
  ⟨3514984,3805068⟩,
  ⟨3514947,3805035⟩,
  ⟨3514910,3805003⟩,
  ⟨3514874,3804970⟩,
  ⟨3514837,3804938⟩,
  ⟨3514800,3804905⟩,
  ⟨3514764,3804872⟩,
  ⟨3514727,3804840⟩,
  ⟨3514690,3804807⟩,
  ⟨3514654,3804775⟩,
  ⟨3514617,3804742⟩,
  ⟨3514580,3804710⟩,
  ⟨3514543,3804677⟩,
  ⟨3514507,3804645⟩,
  ⟨3514470,3804612⟩,
  ⟨3514434,3804580⟩,
  ⟨3514397,3804547⟩,
  ⟨3514360,3804514⟩,
  ⟨3514324,3804482⟩,
  ⟨3514287,3804449⟩,
  ⟨3514250,3804417⟩,
  ⟨3514214,3804384⟩,
  ⟨3514177,3804352⟩,
  ⟨3514140,3804319⟩,
  ⟨3514104,3804287⟩,
  ⟨3514067,3804254⟩,
  ⟨3514030,3804222⟩,
  ⟨3513994,3804189⟩,
  ⟨3513957,3804157⟩,
  ⟨3513920,3804124⟩,
  ⟨3513884,3804092⟩
]

theorem screenA537900Block15200_15232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15200 screenA537900Boundary15232 screenA537900Rows15200_15232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15200 screenA537900Rows15200_15232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15232_15264 : List CellEndpoint := [
  ⟨3513847,3804059⟩,
  ⟨3513811,3804027⟩,
  ⟨3513774,3803994⟩,
  ⟨3513737,3803962⟩,
  ⟨3513701,3803929⟩,
  ⟨3513664,3803897⟩,
  ⟨3513627,3803864⟩,
  ⟨3513591,3803832⟩,
  ⟨3513554,3803799⟩,
  ⟨3513518,3803767⟩,
  ⟨3513481,3803734⟩,
  ⟨3513444,3803702⟩,
  ⟨3513408,3803669⟩,
  ⟨3513371,3803637⟩,
  ⟨3513335,3803604⟩,
  ⟨3513298,3803572⟩,
  ⟨3513261,3803539⟩,
  ⟨3513225,3803507⟩,
  ⟨3513188,3803474⟩,
  ⟨3513152,3803442⟩,
  ⟨3513115,3803409⟩,
  ⟨3513078,3803377⟩,
  ⟨3513042,3803344⟩,
  ⟨3513005,3803312⟩,
  ⟨3512969,3803280⟩,
  ⟨3512932,3803247⟩,
  ⟨3512895,3803215⟩,
  ⟨3512859,3803182⟩,
  ⟨3512822,3803150⟩,
  ⟨3512786,3803117⟩,
  ⟨3512749,3803085⟩,
  ⟨3512713,3803052⟩
]

theorem screenA537900Block15232_15264 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15232 screenA537900Boundary15264 screenA537900Rows15232_15264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15232 screenA537900Rows15232_15264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15264_15296 : List CellEndpoint := [
  ⟨3512676,3803020⟩,
  ⟨3512639,3802987⟩,
  ⟨3512603,3802955⟩,
  ⟨3512566,3802923⟩,
  ⟨3512530,3802890⟩,
  ⟨3512493,3802858⟩,
  ⟨3512457,3802825⟩,
  ⟨3512420,3802793⟩,
  ⟨3512384,3802760⟩,
  ⟨3512347,3802728⟩,
  ⟨3512310,3802696⟩,
  ⟨3512274,3802663⟩,
  ⟨3512237,3802631⟩,
  ⟨3512201,3802598⟩,
  ⟨3512164,3802566⟩,
  ⟨3512128,3802533⟩,
  ⟨3512091,3802501⟩,
  ⟨3512055,3802469⟩,
  ⟨3512018,3802436⟩,
  ⟨3511982,3802404⟩,
  ⟨3511945,3802371⟩,
  ⟨3511909,3802339⟩,
  ⟨3511872,3802307⟩,
  ⟨3511835,3802274⟩,
  ⟨3511799,3802242⟩,
  ⟨3511762,3802209⟩,
  ⟨3511726,3802177⟩,
  ⟨3511689,3802145⟩,
  ⟨3511653,3802112⟩,
  ⟨3511616,3802080⟩,
  ⟨3511580,3802047⟩,
  ⟨3511543,3802015⟩
]

theorem screenA537900Block15264_15296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15264 screenA537900Boundary15296 screenA537900Rows15264_15296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15264 screenA537900Rows15264_15296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15296_15328 : List CellEndpoint := [
  ⟨3511507,3801983⟩,
  ⟨3511470,3801950⟩,
  ⟨3511434,3801918⟩,
  ⟨3511397,3801885⟩,
  ⟨3511361,3801853⟩,
  ⟨3511324,3801821⟩,
  ⟨3511288,3801788⟩,
  ⟨3511251,3801756⟩,
  ⟨3511215,3801724⟩,
  ⟨3511178,3801691⟩,
  ⟨3511142,3801659⟩,
  ⟨3511105,3801626⟩,
  ⟨3511069,3801594⟩,
  ⟨3511032,3801562⟩,
  ⟨3510996,3801529⟩,
  ⟨3510959,3801497⟩,
  ⟨3510923,3801465⟩,
  ⟨3510886,3801432⟩,
  ⟨3510850,3801400⟩,
  ⟨3510813,3801368⟩,
  ⟨3510777,3801335⟩,
  ⟨3510740,3801303⟩,
  ⟨3510704,3801271⟩,
  ⟨3510667,3801238⟩,
  ⟨3510631,3801206⟩,
  ⟨3510595,3801173⟩,
  ⟨3510558,3801141⟩,
  ⟨3510522,3801109⟩,
  ⟨3510485,3801076⟩,
  ⟨3510449,3801044⟩,
  ⟨3510412,3801012⟩,
  ⟨3510376,3800979⟩
]

theorem screenA537900Block15296_15328 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15296 screenA537900Boundary15328 screenA537900Rows15296_15328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15296 screenA537900Rows15296_15328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows15328_15360 : List CellEndpoint := [
  ⟨3510339,3800947⟩,
  ⟨3510303,3800915⟩,
  ⟨3510266,3800882⟩,
  ⟨3510230,3800850⟩,
  ⟨3510193,3800818⟩,
  ⟨3510157,3800786⟩,
  ⟨3510121,3800753⟩,
  ⟨3510084,3800721⟩,
  ⟨3510048,3800689⟩,
  ⟨3510011,3800656⟩,
  ⟨3509975,3800624⟩,
  ⟨3509938,3800592⟩,
  ⟨3509902,3800559⟩,
  ⟨3509866,3800527⟩,
  ⟨3509829,3800495⟩,
  ⟨3509793,3800462⟩,
  ⟨3509756,3800430⟩,
  ⟨3509720,3800398⟩,
  ⟨3509683,3800366⟩,
  ⟨3509647,3800333⟩,
  ⟨3509611,3800301⟩,
  ⟨3509574,3800269⟩,
  ⟨3509538,3800236⟩,
  ⟨3509501,3800204⟩,
  ⟨3509465,3800172⟩,
  ⟨3509428,3800140⟩,
  ⟨3509392,3800107⟩,
  ⟨3509356,3800075⟩,
  ⟨3509319,3800043⟩,
  ⟨3509283,3800010⟩,
  ⟨3509246,3799978⟩,
  ⟨3509210,3799946⟩
]

theorem screenA537900Block15328_15360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15328 screenA537900Boundary15360 screenA537900Rows15328_15360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 15328 screenA537900Rows15328_15360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows14848_14912 : List CellEndpoint := screenA537900Rows14848_14880++screenA537900Rows14880_14912
theorem screenA537900Block14848_14912 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14848 screenA537900Boundary14912 screenA537900Rows14848_14912 :=
  screenA537900Block14848_14880.append screenA537900Block14880_14912

def screenA537900Rows14912_14976 : List CellEndpoint := screenA537900Rows14912_14944++screenA537900Rows14944_14976
theorem screenA537900Block14912_14976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14912 screenA537900Boundary14976 screenA537900Rows14912_14976 :=
  screenA537900Block14912_14944.append screenA537900Block14944_14976

def screenA537900Rows14848_14976 : List CellEndpoint := screenA537900Rows14848_14912++screenA537900Rows14912_14976
theorem screenA537900Block14848_14976 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14848 screenA537900Boundary14976 screenA537900Rows14848_14976 :=
  screenA537900Block14848_14912.append screenA537900Block14912_14976

def screenA537900Rows14976_15040 : List CellEndpoint := screenA537900Rows14976_15008++screenA537900Rows15008_15040
theorem screenA537900Block14976_15040 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14976 screenA537900Boundary15040 screenA537900Rows14976_15040 :=
  screenA537900Block14976_15008.append screenA537900Block15008_15040

def screenA537900Rows15040_15104 : List CellEndpoint := screenA537900Rows15040_15072++screenA537900Rows15072_15104
theorem screenA537900Block15040_15104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15040 screenA537900Boundary15104 screenA537900Rows15040_15104 :=
  screenA537900Block15040_15072.append screenA537900Block15072_15104

def screenA537900Rows14976_15104 : List CellEndpoint := screenA537900Rows14976_15040++screenA537900Rows15040_15104
theorem screenA537900Block14976_15104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14976 screenA537900Boundary15104 screenA537900Rows14976_15104 :=
  screenA537900Block14976_15040.append screenA537900Block15040_15104

def screenA537900Rows14848_15104 : List CellEndpoint := screenA537900Rows14848_14976++screenA537900Rows14976_15104
theorem screenA537900Block14848_15104 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14848 screenA537900Boundary15104 screenA537900Rows14848_15104 :=
  screenA537900Block14848_14976.append screenA537900Block14976_15104

def screenA537900Rows15104_15168 : List CellEndpoint := screenA537900Rows15104_15136++screenA537900Rows15136_15168
theorem screenA537900Block15104_15168 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15104 screenA537900Boundary15168 screenA537900Rows15104_15168 :=
  screenA537900Block15104_15136.append screenA537900Block15136_15168

def screenA537900Rows15168_15232 : List CellEndpoint := screenA537900Rows15168_15200++screenA537900Rows15200_15232
theorem screenA537900Block15168_15232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15168 screenA537900Boundary15232 screenA537900Rows15168_15232 :=
  screenA537900Block15168_15200.append screenA537900Block15200_15232

def screenA537900Rows15104_15232 : List CellEndpoint := screenA537900Rows15104_15168++screenA537900Rows15168_15232
theorem screenA537900Block15104_15232 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15104 screenA537900Boundary15232 screenA537900Rows15104_15232 :=
  screenA537900Block15104_15168.append screenA537900Block15168_15232

def screenA537900Rows15232_15296 : List CellEndpoint := screenA537900Rows15232_15264++screenA537900Rows15264_15296
theorem screenA537900Block15232_15296 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15232 screenA537900Boundary15296 screenA537900Rows15232_15296 :=
  screenA537900Block15232_15264.append screenA537900Block15264_15296

def screenA537900Rows15296_15360 : List CellEndpoint := screenA537900Rows15296_15328++screenA537900Rows15328_15360
theorem screenA537900Block15296_15360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15296 screenA537900Boundary15360 screenA537900Rows15296_15360 :=
  screenA537900Block15296_15328.append screenA537900Block15328_15360

def screenA537900Rows15232_15360 : List CellEndpoint := screenA537900Rows15232_15296++screenA537900Rows15296_15360
theorem screenA537900Block15232_15360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15232 screenA537900Boundary15360 screenA537900Rows15232_15360 :=
  screenA537900Block15232_15296.append screenA537900Block15296_15360

def screenA537900Rows15104_15360 : List CellEndpoint := screenA537900Rows15104_15232++screenA537900Rows15232_15360
theorem screenA537900Block15104_15360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary15104 screenA537900Boundary15360 screenA537900Rows15104_15360 :=
  screenA537900Block15104_15232.append screenA537900Block15232_15360

def screenA537900Rows14848_15360 : List CellEndpoint := screenA537900Rows14848_15104++screenA537900Rows15104_15360
theorem screenA537900Block14848_15360 : GridCertificateBlock screenA537900Parameters screenA537900Boundary14848 screenA537900Boundary15360 screenA537900Rows14848_15360 :=
  screenA537900Block14848_15104.append screenA537900Block15104_15360

end V8.RealModel.ScreenGrid
