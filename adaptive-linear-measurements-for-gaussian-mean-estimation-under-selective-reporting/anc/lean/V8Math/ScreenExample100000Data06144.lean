import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows06144_06176 : List CellEndpoint := [
  ⟨3531131,3812255⟩,
  ⟨3531045,3812174⟩,
  ⟨3530958,3812094⟩,
  ⟨3530872,3812014⟩,
  ⟨3530786,3811933⟩,
  ⟨3530699,3811853⟩,
  ⟨3530613,3811772⟩,
  ⟨3530527,3811692⟩,
  ⟨3530440,3811612⟩,
  ⟨3530354,3811531⟩,
  ⟨3530268,3811451⟩,
  ⟨3530181,3811371⟩,
  ⟨3530095,3811290⟩,
  ⟨3530009,3811210⟩,
  ⟨3529923,3811130⟩,
  ⟨3529836,3811050⟩,
  ⟨3529750,3810969⟩,
  ⟨3529664,3810889⟩,
  ⟨3529578,3810809⟩,
  ⟨3529492,3810729⟩,
  ⟨3529405,3810648⟩,
  ⟨3529319,3810568⟩,
  ⟨3529233,3810488⟩,
  ⟨3529147,3810408⟩,
  ⟨3529061,3810328⟩,
  ⟨3528975,3810248⟩,
  ⟨3528889,3810167⟩,
  ⟨3528802,3810087⟩,
  ⟨3528716,3810007⟩,
  ⟨3528630,3809927⟩,
  ⟨3528544,3809847⟩,
  ⟨3528458,3809767⟩
]

theorem screenExample100000Block06144_06176 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06144 screenExample100000Boundary06176 screenExample100000Rows06144_06176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6144 screenExample100000Rows06144_06176 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06176_06208 : List CellEndpoint := [
  ⟨3528372,3809687⟩,
  ⟨3528286,3809607⟩,
  ⟨3528200,3809527⟩,
  ⟨3528114,3809447⟩,
  ⟨3528028,3809367⟩,
  ⟨3527942,3809287⟩,
  ⟨3527856,3809207⟩,
  ⟨3527770,3809127⟩,
  ⟨3527684,3809047⟩,
  ⟨3527598,3808967⟩,
  ⟨3527512,3808887⟩,
  ⟨3527427,3808807⟩,
  ⟨3527341,3808727⟩,
  ⟨3527255,3808647⟩,
  ⟨3527169,3808567⟩,
  ⟨3527083,3808487⟩,
  ⟨3526997,3808407⟩,
  ⟨3526911,3808327⟩,
  ⟨3526825,3808247⟩,
  ⟨3526740,3808168⟩,
  ⟨3526654,3808088⟩,
  ⟨3526568,3808008⟩,
  ⟨3526482,3807928⟩,
  ⟨3526397,3807848⟩,
  ⟨3526311,3807768⟩,
  ⟨3526225,3807689⟩,
  ⟨3526139,3807609⟩,
  ⟨3526054,3807529⟩,
  ⟨3525968,3807449⟩,
  ⟨3525882,3807370⟩,
  ⟨3525796,3807290⟩,
  ⟨3525711,3807210⟩
]

theorem screenExample100000Block06176_06208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06176 screenExample100000Boundary06208 screenExample100000Rows06176_06208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6176 screenExample100000Rows06176_06208 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06208_06240 : List CellEndpoint := [
  ⟨3525625,3807130⟩,
  ⟨3525539,3807051⟩,
  ⟨3525454,3806971⟩,
  ⟨3525368,3806891⟩,
  ⟨3525282,3806812⟩,
  ⟨3525197,3806732⟩,
  ⟨3525111,3806652⟩,
  ⟨3525026,3806573⟩,
  ⟨3524940,3806493⟩,
  ⟨3524855,3806414⟩,
  ⟨3524769,3806334⟩,
  ⟨3524683,3806254⟩,
  ⟨3524598,3806175⟩,
  ⟨3524512,3806095⟩,
  ⟨3524427,3806016⟩,
  ⟨3524341,3805936⟩,
  ⟨3524256,3805857⟩,
  ⟨3524170,3805777⟩,
  ⟨3524085,3805698⟩,
  ⟨3524000,3805618⟩,
  ⟨3523914,3805539⟩,
  ⟨3523829,3805459⟩,
  ⟨3523743,3805380⟩,
  ⟨3523658,3805300⟩,
  ⟨3523572,3805221⟩,
  ⟨3523487,3805141⟩,
  ⟨3523402,3805062⟩,
  ⟨3523316,3804983⟩,
  ⟨3523231,3804903⟩,
  ⟨3523146,3804824⟩,
  ⟨3523060,3804744⟩,
  ⟨3522975,3804665⟩
]

theorem screenExample100000Block06208_06240 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06208 screenExample100000Boundary06240 screenExample100000Rows06208_06240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6208 screenExample100000Rows06208_06240 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06240_06272 : List CellEndpoint := [
  ⟨3522890,3804586⟩,
  ⟨3522805,3804506⟩,
  ⟨3522719,3804427⟩,
  ⟨3522634,3804348⟩,
  ⟨3522549,3804268⟩,
  ⟨3522464,3804189⟩,
  ⟨3522378,3804110⟩,
  ⟨3522293,3804031⟩,
  ⟨3522208,3803951⟩,
  ⟨3522123,3803872⟩,
  ⟨3522038,3803793⟩,
  ⟨3521952,3803714⟩,
  ⟨3521867,3803634⟩,
  ⟨3521782,3803555⟩,
  ⟨3521697,3803476⟩,
  ⟨3521612,3803397⟩,
  ⟨3521527,3803318⟩,
  ⟨3521442,3803239⟩,
  ⟨3521357,3803159⟩,
  ⟨3521271,3803080⟩,
  ⟨3521186,3803001⟩,
  ⟨3521101,3802922⟩,
  ⟨3521016,3802843⟩,
  ⟨3520931,3802764⟩,
  ⟨3520846,3802685⟩,
  ⟨3520761,3802606⟩,
  ⟨3520676,3802527⟩,
  ⟨3520591,3802448⟩,
  ⟨3520506,3802369⟩,
  ⟨3520421,3802290⟩,
  ⟨3520336,3802211⟩,
  ⟨3520252,3802132⟩
]

theorem screenExample100000Block06240_06272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06240 screenExample100000Boundary06272 screenExample100000Rows06240_06272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6240 screenExample100000Rows06240_06272 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06272_06304 : List CellEndpoint := [
  ⟨3520167,3802053⟩,
  ⟨3520082,3801974⟩,
  ⟨3519997,3801895⟩,
  ⟨3519912,3801816⟩,
  ⟨3519827,3801737⟩,
  ⟨3519742,3801658⟩,
  ⟨3519657,3801579⟩,
  ⟨3519572,3801500⟩,
  ⟨3519488,3801421⟩,
  ⟨3519403,3801342⟩,
  ⟨3519318,3801263⟩,
  ⟨3519233,3801184⟩,
  ⟨3519148,3801106⟩,
  ⟨3519064,3801027⟩,
  ⟨3518979,3800948⟩,
  ⟨3518894,3800869⟩,
  ⟨3518809,3800790⟩,
  ⟨3518725,3800711⟩,
  ⟨3518640,3800633⟩,
  ⟨3518555,3800554⟩,
  ⟨3518471,3800475⟩,
  ⟨3518386,3800396⟩,
  ⟨3518301,3800318⟩,
  ⟨3518216,3800239⟩,
  ⟨3518132,3800160⟩,
  ⟨3518047,3800081⟩,
  ⟨3517963,3800003⟩,
  ⟨3517878,3799924⟩,
  ⟨3517793,3799845⟩,
  ⟨3517709,3799767⟩,
  ⟨3517624,3799688⟩,
  ⟨3517540,3799609⟩
]

theorem screenExample100000Block06272_06304 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06272 screenExample100000Boundary06304 screenExample100000Rows06272_06304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6272 screenExample100000Rows06272_06304 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06304_06336 : List CellEndpoint := [
  ⟨3517455,3799531⟩,
  ⟨3517370,3799452⟩,
  ⟨3517286,3799374⟩,
  ⟨3517201,3799295⟩,
  ⟨3517117,3799216⟩,
  ⟨3517032,3799138⟩,
  ⟨3516948,3799059⟩,
  ⟨3516863,3798981⟩,
  ⟨3516779,3798902⟩,
  ⟨3516694,3798824⟩,
  ⟨3516610,3798745⟩,
  ⟨3516525,3798667⟩,
  ⟨3516441,3798588⟩,
  ⟨3516357,3798510⟩,
  ⟨3516272,3798431⟩,
  ⟨3516188,3798353⟩,
  ⟨3516103,3798274⟩,
  ⟨3516019,3798196⟩,
  ⟨3515935,3798117⟩,
  ⟨3515850,3798039⟩,
  ⟨3515766,3797960⟩,
  ⟨3515682,3797882⟩,
  ⟨3515597,3797804⟩,
  ⟨3515513,3797725⟩,
  ⟨3515429,3797647⟩,
  ⟨3515345,3797568⟩,
  ⟨3515260,3797490⟩,
  ⟨3515176,3797412⟩,
  ⟨3515092,3797333⟩,
  ⟨3515008,3797255⟩,
  ⟨3514923,3797177⟩,
  ⟨3514839,3797099⟩
]

theorem screenExample100000Block06304_06336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06304 screenExample100000Boundary06336 screenExample100000Rows06304_06336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6304 screenExample100000Rows06304_06336 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06336_06368 : List CellEndpoint := [
  ⟨3514755,3797020⟩,
  ⟨3514671,3796942⟩,
  ⟨3514587,3796864⟩,
  ⟨3514502,3796785⟩,
  ⟨3514418,3796707⟩,
  ⟨3514334,3796629⟩,
  ⟨3514250,3796551⟩,
  ⟨3514166,3796473⟩,
  ⟨3514082,3796394⟩,
  ⟨3513998,3796316⟩,
  ⟨3513913,3796238⟩,
  ⟨3513829,3796160⟩,
  ⟨3513745,3796082⟩,
  ⟨3513661,3796004⟩,
  ⟨3513577,3795925⟩,
  ⟨3513493,3795847⟩,
  ⟨3513409,3795769⟩,
  ⟨3513325,3795691⟩,
  ⟨3513241,3795613⟩,
  ⟨3513157,3795535⟩,
  ⟨3513073,3795457⟩,
  ⟨3512989,3795379⟩,
  ⟨3512905,3795301⟩,
  ⟨3512821,3795223⟩,
  ⟨3512737,3795145⟩,
  ⟨3512654,3795067⟩,
  ⟨3512570,3794989⟩,
  ⟨3512486,3794911⟩,
  ⟨3512402,3794833⟩,
  ⟨3512318,3794755⟩,
  ⟨3512234,3794677⟩,
  ⟨3512150,3794599⟩
]

theorem screenExample100000Block06336_06368 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06336 screenExample100000Boundary06368 screenExample100000Rows06336_06368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6336 screenExample100000Rows06336_06368 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06368_06400 : List CellEndpoint := [
  ⟨3512066,3794521⟩,
  ⟨3511983,3794443⟩,
  ⟨3511899,3794365⟩,
  ⟨3511815,3794287⟩,
  ⟨3511731,3794209⟩,
  ⟨3511647,3794131⟩,
  ⟨3511564,3794054⟩,
  ⟨3511480,3793976⟩,
  ⟨3511396,3793898⟩,
  ⟨3511312,3793820⟩,
  ⟨3511229,3793742⟩,
  ⟨3511145,3793664⟩,
  ⟨3511061,3793587⟩,
  ⟨3510977,3793509⟩,
  ⟨3510894,3793431⟩,
  ⟨3510810,3793353⟩,
  ⟨3510726,3793275⟩,
  ⟨3510643,3793198⟩,
  ⟨3510559,3793120⟩,
  ⟨3510475,3793042⟩,
  ⟨3510392,3792964⟩,
  ⟨3510308,3792887⟩,
  ⟨3510225,3792809⟩,
  ⟨3510141,3792731⟩,
  ⟨3510057,3792654⟩,
  ⟨3509974,3792576⟩,
  ⟨3509890,3792498⟩,
  ⟨3509807,3792421⟩,
  ⟨3509723,3792343⟩,
  ⟨3509640,3792265⟩,
  ⟨3509556,3792188⟩,
  ⟨3509473,3792110⟩
]

theorem screenExample100000Block06368_06400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06368 screenExample100000Boundary06400 screenExample100000Rows06368_06400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6368 screenExample100000Rows06368_06400 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06144_06208 : List CellEndpoint := screenExample100000Rows06144_06176++screenExample100000Rows06176_06208
theorem screenExample100000Block06144_06208 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06144 screenExample100000Boundary06208 screenExample100000Rows06144_06208 :=
  screenExample100000Block06144_06176.append screenExample100000Block06176_06208

def screenExample100000Rows06208_06272 : List CellEndpoint := screenExample100000Rows06208_06240++screenExample100000Rows06240_06272
theorem screenExample100000Block06208_06272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06208 screenExample100000Boundary06272 screenExample100000Rows06208_06272 :=
  screenExample100000Block06208_06240.append screenExample100000Block06240_06272

def screenExample100000Rows06144_06272 : List CellEndpoint := screenExample100000Rows06144_06208++screenExample100000Rows06208_06272
theorem screenExample100000Block06144_06272 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06144 screenExample100000Boundary06272 screenExample100000Rows06144_06272 :=
  screenExample100000Block06144_06208.append screenExample100000Block06208_06272

def screenExample100000Rows06272_06336 : List CellEndpoint := screenExample100000Rows06272_06304++screenExample100000Rows06304_06336
theorem screenExample100000Block06272_06336 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06272 screenExample100000Boundary06336 screenExample100000Rows06272_06336 :=
  screenExample100000Block06272_06304.append screenExample100000Block06304_06336

def screenExample100000Rows06336_06400 : List CellEndpoint := screenExample100000Rows06336_06368++screenExample100000Rows06368_06400
theorem screenExample100000Block06336_06400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06336 screenExample100000Boundary06400 screenExample100000Rows06336_06400 :=
  screenExample100000Block06336_06368.append screenExample100000Block06368_06400

def screenExample100000Rows06272_06400 : List CellEndpoint := screenExample100000Rows06272_06336++screenExample100000Rows06336_06400
theorem screenExample100000Block06272_06400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06272 screenExample100000Boundary06400 screenExample100000Rows06272_06400 :=
  screenExample100000Block06272_06336.append screenExample100000Block06336_06400

def screenExample100000Rows06144_06400 : List CellEndpoint := screenExample100000Rows06144_06272++screenExample100000Rows06272_06400
theorem screenExample100000Block06144_06400 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06144 screenExample100000Boundary06400 screenExample100000Rows06144_06400 :=
  screenExample100000Block06144_06272.append screenExample100000Block06272_06400

end V8.RealModel.ScreenGrid
