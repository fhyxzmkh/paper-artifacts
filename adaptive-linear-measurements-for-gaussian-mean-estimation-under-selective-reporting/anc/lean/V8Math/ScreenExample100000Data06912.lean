import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows06912_06944 : List CellEndpoint := [
  ⟨3468012,3753644⟩,
  ⟨3467933,3753571⟩,
  ⟨3467855,3753499⟩,
  ⟨3467777,3753426⟩,
  ⟨3467699,3753354⟩,
  ⟨3467620,3753281⟩,
  ⟨3467542,3753209⟩,
  ⟨3467464,3753136⟩,
  ⟨3467386,3753064⟩,
  ⟨3467308,3752991⟩,
  ⟨3467229,3752919⟩,
  ⟨3467151,3752847⟩,
  ⟨3467073,3752774⟩,
  ⟨3466995,3752702⟩,
  ⟨3466917,3752630⟩,
  ⟨3466839,3752557⟩,
  ⟨3466760,3752485⟩,
  ⟨3466682,3752412⟩,
  ⟨3466604,3752340⟩,
  ⟨3466526,3752268⟩,
  ⟨3466448,3752195⟩,
  ⟨3466370,3752123⟩,
  ⟨3466292,3752051⟩,
  ⟨3466214,3751979⟩,
  ⟨3466136,3751906⟩,
  ⟨3466058,3751834⟩,
  ⟨3465980,3751762⟩,
  ⟨3465902,3751690⟩,
  ⟨3465824,3751617⟩,
  ⟨3465746,3751545⟩,
  ⟨3465668,3751473⟩,
  ⟨3465590,3751401⟩
]

theorem screenExample100000Block06912_06944 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06912 screenExample100000Boundary06944 screenExample100000Rows06912_06944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6912 screenExample100000Rows06912_06944 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06944_06976 : List CellEndpoint := [
  ⟨3465512,3751328⟩,
  ⟨3465434,3751256⟩,
  ⟨3465356,3751184⟩,
  ⟨3465278,3751112⟩,
  ⟨3465200,3751040⟩,
  ⟨3465122,3750968⟩,
  ⟨3465044,3750895⟩,
  ⟨3464966,3750823⟩,
  ⟨3464888,3750751⟩,
  ⟨3464810,3750679⟩,
  ⟨3464732,3750607⟩,
  ⟨3464654,3750535⟩,
  ⟨3464577,3750463⟩,
  ⟨3464499,3750391⟩,
  ⟨3464421,3750318⟩,
  ⟨3464343,3750246⟩,
  ⟨3464265,3750174⟩,
  ⟨3464187,3750102⟩,
  ⟨3464110,3750030⟩,
  ⟨3464032,3749958⟩,
  ⟨3463954,3749886⟩,
  ⟨3463876,3749814⟩,
  ⟨3463798,3749742⟩,
  ⟨3463721,3749670⟩,
  ⟨3463643,3749598⟩,
  ⟨3463565,3749526⟩,
  ⟨3463487,3749454⟩,
  ⟨3463410,3749382⟩,
  ⟨3463332,3749310⟩,
  ⟨3463254,3749238⟩,
  ⟨3463176,3749166⟩,
  ⟨3463099,3749095⟩
]

theorem screenExample100000Block06944_06976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06944 screenExample100000Boundary06976 screenExample100000Rows06944_06976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6944 screenExample100000Rows06944_06976 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06976_07008 : List CellEndpoint := [
  ⟨3463021,3749023⟩,
  ⟨3462943,3748951⟩,
  ⟨3462866,3748879⟩,
  ⟨3462788,3748807⟩,
  ⟨3462710,3748735⟩,
  ⟨3462633,3748663⟩,
  ⟨3462555,3748591⟩,
  ⟨3462477,3748520⟩,
  ⟨3462400,3748448⟩,
  ⟨3462322,3748376⟩,
  ⟨3462245,3748304⟩,
  ⟨3462167,3748232⟩,
  ⟨3462089,3748160⟩,
  ⟨3462012,3748089⟩,
  ⟨3461934,3748017⟩,
  ⟨3461857,3747945⟩,
  ⟨3461779,3747873⟩,
  ⟨3461702,3747801⟩,
  ⟨3461624,3747730⟩,
  ⟨3461547,3747658⟩,
  ⟨3461469,3747586⟩,
  ⟨3461392,3747515⟩,
  ⟨3461314,3747443⟩,
  ⟨3461237,3747371⟩,
  ⟨3461159,3747299⟩,
  ⟨3461082,3747228⟩,
  ⟨3461004,3747156⟩,
  ⟨3460927,3747084⟩,
  ⟨3460850,3747013⟩,
  ⟨3460772,3746941⟩,
  ⟨3460695,3746869⟩,
  ⟨3460617,3746798⟩
]

theorem screenExample100000Block06976_07008 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06976 screenExample100000Boundary07008 screenExample100000Rows06976_07008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 6976 screenExample100000Rows06976_07008 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07008_07040 : List CellEndpoint := [
  ⟨3460540,3746726⟩,
  ⟨3460463,3746655⟩,
  ⟨3460385,3746583⟩,
  ⟨3460308,3746511⟩,
  ⟨3460230,3746440⟩,
  ⟨3460153,3746368⟩,
  ⟨3460076,3746297⟩,
  ⟨3459998,3746225⟩,
  ⟨3459921,3746154⟩,
  ⟨3459844,3746082⟩,
  ⟨3459767,3746010⟩,
  ⟨3459689,3745939⟩,
  ⟨3459612,3745867⟩,
  ⟨3459535,3745796⟩,
  ⟨3459457,3745724⟩,
  ⟨3459380,3745653⟩,
  ⟨3459303,3745581⟩,
  ⟨3459226,3745510⟩,
  ⟨3459148,3745438⟩,
  ⟨3459071,3745367⟩,
  ⟨3458994,3745296⟩,
  ⟨3458917,3745224⟩,
  ⟨3458840,3745153⟩,
  ⟨3458762,3745081⟩,
  ⟨3458685,3745010⟩,
  ⟨3458608,3744938⟩,
  ⟨3458531,3744867⟩,
  ⟨3458454,3744796⟩,
  ⟨3458377,3744724⟩,
  ⟨3458300,3744653⟩,
  ⟨3458222,3744582⟩,
  ⟨3458145,3744510⟩
]

theorem screenExample100000Block07008_07040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07008 screenExample100000Boundary07040 screenExample100000Rows07008_07040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7008 screenExample100000Rows07008_07040 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07040_07072 : List CellEndpoint := [
  ⟨3458068,3744439⟩,
  ⟨3457991,3744368⟩,
  ⟨3457914,3744296⟩,
  ⟨3457837,3744225⟩,
  ⟨3457760,3744154⟩,
  ⟨3457683,3744082⟩,
  ⟨3457606,3744011⟩,
  ⟨3457529,3743940⟩,
  ⟨3457452,3743869⟩,
  ⟨3457375,3743797⟩,
  ⟨3457298,3743726⟩,
  ⟨3457221,3743655⟩,
  ⟨3457144,3743584⟩,
  ⟨3457067,3743512⟩,
  ⟨3456990,3743441⟩,
  ⟨3456913,3743370⟩,
  ⟨3456836,3743299⟩,
  ⟨3456759,3743228⟩,
  ⟨3456682,3743156⟩,
  ⟨3456605,3743085⟩,
  ⟨3456528,3743014⟩,
  ⟨3456451,3742943⟩,
  ⟨3456374,3742872⟩,
  ⟨3456297,3742801⟩,
  ⟨3456220,3742729⟩,
  ⟨3456144,3742658⟩,
  ⟨3456067,3742587⟩,
  ⟨3455990,3742516⟩,
  ⟨3455913,3742445⟩,
  ⟨3455836,3742374⟩,
  ⟨3455759,3742303⟩,
  ⟨3455682,3742232⟩
]

theorem screenExample100000Block07040_07072 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07040 screenExample100000Boundary07072 screenExample100000Rows07040_07072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7040 screenExample100000Rows07040_07072 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07072_07104 : List CellEndpoint := [
  ⟨3455606,3742161⟩,
  ⟨3455529,3742090⟩,
  ⟨3455452,3742019⟩,
  ⟨3455375,3741948⟩,
  ⟨3455298,3741877⟩,
  ⟨3455222,3741806⟩,
  ⟨3455145,3741735⟩,
  ⟨3455068,3741664⟩,
  ⟨3454991,3741593⟩,
  ⟨3454915,3741522⟩,
  ⟨3454838,3741451⟩,
  ⟨3454761,3741380⟩,
  ⟨3454685,3741309⟩,
  ⟨3454608,3741238⟩,
  ⟨3454531,3741167⟩,
  ⟨3454455,3741096⟩,
  ⟨3454378,3741025⟩,
  ⟨3454301,3740954⟩,
  ⟨3454225,3740883⟩,
  ⟨3454148,3740812⟩,
  ⟨3454071,3740742⟩,
  ⟨3453995,3740671⟩,
  ⟨3453918,3740600⟩,
  ⟨3453841,3740529⟩,
  ⟨3453765,3740458⟩,
  ⟨3453688,3740387⟩,
  ⟨3453612,3740317⟩,
  ⟨3453535,3740246⟩,
  ⟨3453459,3740175⟩,
  ⟨3453382,3740104⟩,
  ⟨3453306,3740033⟩,
  ⟨3453229,3739963⟩
]

theorem screenExample100000Block07072_07104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07072 screenExample100000Boundary07104 screenExample100000Rows07072_07104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7072 screenExample100000Rows07072_07104 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07104_07136 : List CellEndpoint := [
  ⟨3453152,3739892⟩,
  ⟨3453076,3739821⟩,
  ⟨3452999,3739750⟩,
  ⟨3452923,3739680⟩,
  ⟨3452846,3739609⟩,
  ⟨3452770,3739538⟩,
  ⟨3452694,3739467⟩,
  ⟨3452617,3739397⟩,
  ⟨3452541,3739326⟩,
  ⟨3452464,3739255⟩,
  ⟨3452388,3739185⟩,
  ⟨3452311,3739114⟩,
  ⟨3452235,3739043⟩,
  ⟨3452158,3738973⟩,
  ⟨3452082,3738902⟩,
  ⟨3452006,3738831⟩,
  ⟨3451929,3738761⟩,
  ⟨3451853,3738690⟩,
  ⟨3451777,3738619⟩,
  ⟨3451700,3738549⟩,
  ⟨3451624,3738478⟩,
  ⟨3451548,3738408⟩,
  ⟨3451471,3738337⟩,
  ⟨3451395,3738266⟩,
  ⟨3451319,3738196⟩,
  ⟨3451242,3738125⟩,
  ⟨3451166,3738055⟩,
  ⟨3451090,3737984⟩,
  ⟨3451013,3737914⟩,
  ⟨3450937,3737843⟩,
  ⟨3450861,3737773⟩,
  ⟨3450785,3737702⟩
]

theorem screenExample100000Block07104_07136 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07104 screenExample100000Boundary07136 screenExample100000Rows07104_07136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7104 screenExample100000Rows07104_07136 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows07136_07168 : List CellEndpoint := [
  ⟨3450708,3737632⟩,
  ⟨3450632,3737561⟩,
  ⟨3450556,3737491⟩,
  ⟨3450480,3737420⟩,
  ⟨3450403,3737350⟩,
  ⟨3450327,3737279⟩,
  ⟨3450251,3737209⟩,
  ⟨3450175,3737138⟩,
  ⟨3450099,3737068⟩,
  ⟨3450022,3736998⟩,
  ⟨3449946,3736927⟩,
  ⟨3449870,3736857⟩,
  ⟨3449794,3736786⟩,
  ⟨3449718,3736716⟩,
  ⟨3449642,3736646⟩,
  ⟨3449566,3736575⟩,
  ⟨3449490,3736505⟩,
  ⟨3449413,3736435⟩,
  ⟨3449337,3736364⟩,
  ⟨3449261,3736294⟩,
  ⟨3449185,3736224⟩,
  ⟨3449109,3736153⟩,
  ⟨3449033,3736083⟩,
  ⟨3448957,3736013⟩,
  ⟨3448881,3735942⟩,
  ⟨3448805,3735872⟩,
  ⟨3448729,3735802⟩,
  ⟨3448653,3735732⟩,
  ⟨3448577,3735661⟩,
  ⟨3448501,3735591⟩,
  ⟨3448425,3735521⟩,
  ⟨3448349,3735451⟩
]

theorem screenExample100000Block07136_07168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07136 screenExample100000Boundary07168 screenExample100000Rows07136_07168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 7136 screenExample100000Rows07136_07168 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows06912_06976 : List CellEndpoint := screenExample100000Rows06912_06944++screenExample100000Rows06944_06976
theorem screenExample100000Block06912_06976 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06912 screenExample100000Boundary06976 screenExample100000Rows06912_06976 :=
  screenExample100000Block06912_06944.append screenExample100000Block06944_06976

def screenExample100000Rows06976_07040 : List CellEndpoint := screenExample100000Rows06976_07008++screenExample100000Rows07008_07040
theorem screenExample100000Block06976_07040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06976 screenExample100000Boundary07040 screenExample100000Rows06976_07040 :=
  screenExample100000Block06976_07008.append screenExample100000Block07008_07040

def screenExample100000Rows06912_07040 : List CellEndpoint := screenExample100000Rows06912_06976++screenExample100000Rows06976_07040
theorem screenExample100000Block06912_07040 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06912 screenExample100000Boundary07040 screenExample100000Rows06912_07040 :=
  screenExample100000Block06912_06976.append screenExample100000Block06976_07040

def screenExample100000Rows07040_07104 : List CellEndpoint := screenExample100000Rows07040_07072++screenExample100000Rows07072_07104
theorem screenExample100000Block07040_07104 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07040 screenExample100000Boundary07104 screenExample100000Rows07040_07104 :=
  screenExample100000Block07040_07072.append screenExample100000Block07072_07104

def screenExample100000Rows07104_07168 : List CellEndpoint := screenExample100000Rows07104_07136++screenExample100000Rows07136_07168
theorem screenExample100000Block07104_07168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07104 screenExample100000Boundary07168 screenExample100000Rows07104_07168 :=
  screenExample100000Block07104_07136.append screenExample100000Block07136_07168

def screenExample100000Rows07040_07168 : List CellEndpoint := screenExample100000Rows07040_07104++screenExample100000Rows07104_07168
theorem screenExample100000Block07040_07168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary07040 screenExample100000Boundary07168 screenExample100000Rows07040_07168 :=
  screenExample100000Block07040_07104.append screenExample100000Block07104_07168

def screenExample100000Rows06912_07168 : List CellEndpoint := screenExample100000Rows06912_07040++screenExample100000Rows07040_07168
theorem screenExample100000Block06912_07168 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary06912 screenExample100000Boundary07168 screenExample100000Rows06912_07168 :=
  screenExample100000Block06912_07040.append screenExample100000Block07040_07168

end V8.RealModel.ScreenGrid
